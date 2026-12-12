import Std

/- OEIS A322099. Infinite family and reduction to two finite checks.
   Credit: @JadynSopha. The matching and period-eight moves follow @jaykobdetar.
   The template replaces each cap path with a longer path containing a fresh cap. -/
namespace Sun

def gap (x y : Nat) : Int := (x : Int) * x - (y : Int) * y

def total : List Nat → Rat
  | x :: y :: t => 1 / (gap x y : Rat) + total (y :: t)
  | _ => 0

def Witness (n : Nat) (p : List Nat) : Prop :=
  p.Perm (List.range' 1 n) ∧ p.headD 0 < p.getLastD 0 ∧ total p = 0

def Good (n : Nat) := ∃ p, Witness n p

def reorder : Nat → List Nat → List Nat
  | 0, p => p
  | k+1, p =>
    let q := reorder k p
    let b := fun x : Nat => x / 2^k % 2 == 0
    q.filter b ++ q.filter (fun x => !b x)

theorem reo_perm (k : Nat) (p : List Nat) : (reorder k p).Perm p := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (List.filter_append_perm _ _).trans ih

/-- A sufficient reduction. R must retain the certificate's endpoint constraints. -/
theorem lift_all (R : Nat → Prop)
    (small : ∀ m, 8 ≤ m → m < 6000 → Good m)
    (bases : ∀ m, 6000 ≤ m → m < 12720 → R m)
    (step : ∀ m, 6000 ≤ m → R m → R (m+6720))
    (expand : ∀ m, 6000 ≤ m → R m → Good m)
    (n : Nat) (hn : 8 ≤ n) : Good n := by
  by_cases h : n < 6000
  · exact small n hn h
  apply expand n (by omega)
  clear hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n < 12720
    · exact bases n (by omega) b
    have s := step (n-6720) (by omega) (ih (n-6720) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 6720 ≤ n)] at s
end Sun
namespace Sun
abbrev Edge := Int × Int
def cost (x s : Rat) (e : Edge) : Rat :=
  let u := x - s * (e.1 : Rat)
  let v := x - s * (e.2 : Rat)
  1 / (u*u-v*v)
def mass (x s : Rat) : List Edge → Rat
  | [] => 0
  | e::es => cost x s e + mass x s es
def Neutral (es : List Edge) := ∀ x s : Rat, mass x s es = 0

theorem mass_append (x s : Rat) (a b : List Edge) :
    mass x s (a++b) = mass x s a + mass x s b := by
  induction a with
  | nil => simp [mass,Rat.zero_add]
  | cons e l ih => simp only [List.cons_append,mass,ih,Rat.add_assoc]

theorem Neutral.join {a b : List Edge} (ha : Neutral a) (hb : Neutral b) :
    Neutral (a++b) := by
  intro x s
  rw [mass_append,ha x s,hb x s,Rat.add_zero]

theorem Neutral.collect {α : Type} (l : List α) (f : α → List Edge)
    (h : ∀ a, Neutral (f a)) : Neutral (l.flatMap f) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih => exact (h a).join ih

def place (a b : Int) (rev : Bool) (l : List Edge) :=
  l.map fun (u,v) => if rev then (a+b*v,a+b*u) else (a+b*u,a+b*v)

theorem placed (a b : Int) (r : Bool) (l : List Edge) (x s : Rat) :
    mass x s (place a b r l) =
    (if r then (-1:Rat) else 1) * mass (x-s*a) (s*b) l := by
  induction l with
  | nil => simp [place,mass]
  | cons e l ih =>
    rcases e with ⟨u,v⟩
    simp only [place,List.map_cons,mass, Rat.mul_add] at *
    rw [ih]
    have h (i : Int) : x - s * ((a+b*i : Int):Rat) = x-s*a-s*b*i := by
      rw [Rat.intCast_add,Rat.intCast_mul]
      grind
    cases r <;> simp [cost] <;> grind

theorem Neutral.atPlace {l : List Edge} (hl : Neutral l) (a b : Int) (r : Bool) :
    Neutral (place a b r l) := by
  intro x s
  rw [placed,hl,Rat.mul_zero]

def packet (c : Int) (ds : List Int) : List Edge := ds.map (fun d => (c-d,c+d))
def recip : List Int → Rat
  | [] => 0
  | d::t => (d:Rat)⁻¹ + recip t

theorem packet_mass (c : Int) (ds : List Int) (x s : Rat) :
    mass x s (packet c ds) = recip ds * (4*s*(x-s*c))⁻¹ := by
  induction ds with
  | nil => simp [mass,recip,packet]
  | cons d t ih =>
    have h : (x-s*((c-d:Int):Rat))*(x-s*((c-d:Int):Rat)) -
        (x-s*((c+d:Int):Rat))*(x-s*((c+d:Int):Rat)) = 4*s*(x-s*c)*(d:Rat) := by
      rw [Rat.intCast_sub,Rat.intCast_add]
      grind
    change cost x s (c-d,c+d) + mass x s (packet c t) = _
    simp only [cost,h,Rat.div_def,Rat.one_mul,Rat.inv_mul_rev,ih,recip,Rat.add_mul]

theorem balanced (c : Int) (ds : List Int) (h : recip ds = 0) : Neutral (packet c ds) := by
  intro x s
  rw [packet_mass,h,Rat.zero_mul]
def halfM := packet 30 [30,15,10,-5] ++ packet 41 [40,35,14,-8] ++
  packet 31 [28,21,-20,15,-10] ++ packet 24 [20,12,6,5,-2] ++ packet 11 [6,3,-2]
def pairs84 := halfM ++ place 83 (-1) false halfM
def links := packet 11 [-2,3,6] ++ packet 9 [-2,3,6]
def moves := packet 6 [6,3,2,-1] ++ packet 8 [6,3,2,-1]
theorem pairs_ok : Neutral pairs84 := by
  have h : Neutral halfM := by
    unfold halfM
    repeat' first | apply Neutral.join | apply balanced | decide +kernel
  exact h.join (h.atPlace _ _ _)
theorem links_ok : Neutral links := by
  unfold links
  repeat' first | apply Neutral.join | apply balanced | decide +kernel
theorem moves_ok : Neutral moves := by
  unfold moves
  repeat' first | apply Neutral.join | apply balanced | decide +kernel

def rows := (List.range 35).filter fun i => !(25 ≤ i && i < 30 || [3,11,12,13,14,15,17].contains i)
def backwards (i : Nat) := [5,6,8].contains i || (![7,9].contains i && [0,2,4].contains (i%5))
end Sun
namespace Sun
theorem mass_perm (x s : Rat) {l r : List Edge} (h : l.Perm r) :
    mass x s l = mass x s r := by
  induction h with
  | nil => rfl
  | cons e h ih => simp only [mass,ih]
  | swap a b l => simp only [mass]; grind
  | trans _ _ h g => exact h.trans g

def offsets (n : Int) : List Nat → List Edge
  | a::b::t => (n-a,n-b)::offsets n (b::t)
  | _ => []
theorem offsets_total (n : Int) (p : List Nat) :
    mass n 1 (offsets n p) = total p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b t =>
      rw [offsets,mass,ih,total]
      have h (i : Nat) : (n:Rat) - 1 * ((n-(i:Int):Int):Rat) = ((i:Int):Rat) := by
        rw [Rat.intCast_sub]
        grind
      simp only [cost,h]
      simp only [gap,Rat.intCast_sub,Rat.intCast_mul]

def support84 := pairs84.flatMap fun p => [p.1.toNat,p.2.toNat]
set_option maxHeartbeats 4000000 in
theorem matching_coverage : support84.Perm (List.range 84) := by
  have h : reorder 7 support84 = List.range 84 := by decide +kernel
  exact (reo_perm 7 support84).symm.trans (h ▸ List.Perm.refl _ : (reorder 7 support84).Perm (List.range 84))

end Sun

/- Local paths. Code 2i selects column a, code 2i+1 selects column b at level i. -/
namespace Sun
abbrev Piece := List Nat × List Nat × List Nat
def old (t : Piece) := t.2.1
def full (t : Piece) := t.1 ++ old t ++ t.2.2
def pieces : List Piece := [
  ([161, 121],[1, 0],[120, 160]),
  ([162, 122],[2, 3],[123, 163]),
  ([165, 125],[5, 4],[124, 164]),
  ([166, 126],[6, 30],[90, 70, 50, 110, 170, 150, 130, 190]),
  ([169, 129],[9, 8],[128, 168]),
  ([181, 141],[21, 20],[140, 180]),
  ([182, 142],[22, 14, 15, 23],[143, 183]),
  ([185, 145],[25, 13, 12, 24],[144, 184]),
  ([186, 146],[26, 18, 19, 27],[147, 187]),
  ([189, 149],[29, 17, 16, 28],[148, 188]),
  ([191, 131, 151, 171, 111, 51, 71, 91],[31, 7],[127, 167]),
  ([192, 132, 152, 172, 112, 52, 72, 92],[32, 33],[93, 73, 53, 113, 173, 153, 133, 193]),
  ([195, 135, 155, 175, 115, 55, 75, 95],[35, 11, 10, 34],[94, 74, 54, 114, 174, 154, 134, 194]),
  ([196, 136, 156, 176, 116, 56, 76, 96],[36, 37],[97, 77, 57, 117, 177, 157, 137, 197]),
  ([199, 139, 159, 179, 119, 59, 79, 99],[39, 38],[98, 78, 58, 118, 178, 158, 138, 198]),
  ([201, 81],[41, 40],[80, 200]),
  ([202, 82],[42, 43],[83, 203]),
  ([205, 85],[45, 44],[84, 204]),
  ([206, 86],[46, 47],[87, 207]),
  ([209, 89],[49, 48],[88, 208]),
  ([221, 101],[61, 60],[100, 220]),
  ([222, 102],[62, 63],[103, 223]),
  ([225, 105],[65, 64],[104, 224]),
  ([226, 106],[66, 67],[107, 227]),
  ([229, 109],[69, 68],[108, 228])]

def adjacent : List Nat → List (Nat × Nat)
  | x::y::t => (x,y)::adjacent (y::t)
  | _ => []
def horizontals := rows.map fun i => if backwards i then (2*i+1,2*i) else (2*i,2*i+1)
def enc (a b : Nat) (r : Bool) (es : List Edge) :=
  es.map fun (u,v) => if r then (a+b*v.toNat,a+b*u.toNat) else (a+b*u.toNat,a+b*v.toNat)
def shortEdges := horizontals ++ enc 0 2 false links ++ enc 1 2 true links
def band (d : Nat) := (List.range 10).flatMap fun i =>
  enc (d+i) 10 (i%4==1 || i%4==2) moves
def longEdges := shortEdges ++ band 0 ++ band 80
def byCode (p : Nat × Nat) := 256*p.1+p.2
def radix {α : Type} (f : α → Nat) : Nat → List α → List α
  | 0, p => p
  | k+1, p =>
    let q := radix f k p
    let b := fun x => f x / 2^k % 2 == 0
    q.filter b ++ q.filter (fun x => !b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem radix_ok {α : Type} (f : α → Nat) (k : Nat) (p : List α) : (radix f k p).Perm p := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (List.filter_append_perm _ _).trans ih
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem bySort {α : Type} (f : α → Nat) (k : Nat) {a b : List α}
    (h : radix f k a = radix f k b) : a.Perm b := by
  have g := radix_ok f k a
  rw [h] at g
  exact g.symm.trans (radix_ok _ _ _)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem short_ok : (pieces.flatMap fun t => adjacent (old t)).Perm shortEdges :=
  bySort byCode 16 (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem long_ok : (pieces.flatMap fun t => adjacent (full t)).Perm longEdges :=
  bySort byCode 16 (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem code_coverage : (pieces.flatMap full).Perm
    ((pieces.flatMap old).map (160+·) ++ List.range 160) :=
  bySort id 8 (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem ends_ok : ∀ t ∈ pieces, (full t).head? = (old t).head?.map (160+·) ∧
    (full t).getLast? = (old t).getLast?.map (160+·) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem bounds_ok : ∀ t ∈ pieces, (∀ i ∈ old t, i < 70) ∧ (∀ i ∈ full t, i < 230) := by decide +kernel

end Sun

/- Permutation and endpoint proofs. -/
namespace Sun

set_option maxHeartbeats 1500000 in
theorem pointwise {α β : Type} {f g : α → List β} (l : List α)
    (h : ∀ a ∈ l, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h a (by simp)).append (ih fun x hx => h x (by simp [hx]))

set_option maxHeartbeats 1500000 in
theorem exchange {α : Type} (a b c : List α) : (a++b++c).Perm (a++c++b) := by
  rw [List.append_assoc,List.append_assoc]
  exact List.perm_append_comm.append_left _
set_option maxHeartbeats 1500000 in
theorem distribute {α β : Type} (l : List α) (f g : α → List β) :
    (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    apply (ih.append_left _).trans
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
set_option maxHeartbeats 1500000 in
theorem transposeList {α β γ : Type} (l : List α) (r : List β) (f : α → β → List γ) :
    (l.flatMap fun a => r.flatMap (f a)).Perm (r.flatMap fun b => l.flatMap fun a => f a b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact ((List.Perm.refl _).append ih).trans (distribute _ _ _).symm

def col (p : Edge) (i : Nat) := if i%2=0 then p.1.toNat else p.2.toNat
def off (p : Edge) (i : Nat) := 84*(i/2)+col p i
def label (n : Nat) (p : Edge) (i : Nat) := n - off p i
set_option maxHeartbeats 1500000 in
theorem shiftLabel (n : Nat) (p : Edge) (i : Nat) :
    label (n+6720) p (160+i) = label n p i := by
  unfold label off col
  split <;> split <;> omega
set_option maxHeartbeats 1500000 in
theorem pairBounds : ∀ p ∈ pairs84, 0 ≤ p.1 ∧ p.1 < 84 ∧ 0 ≤ p.2 ∧ p.2 < 84 := by
  decide +kernel
set_option maxHeartbeats 1500000 in
theorem off_bound (p : Edge) (hp : p ∈ pairs84) (i k : Nat) (h : i < 2*k) :
    off p i < 84*k := by
  have := pairBounds p hp
  unfold off col
  split <;> omega

def both (p : Edge) := [p.1.toNat,p.2.toNat]
set_option maxHeartbeats 1500000 in
theorem wideRow (r : Nat) :
    (pairs84.flatMap fun p => [off p (2*r), off p (2*r+1)]).Perm
      (List.range' (84*r) 84) := by
  have hh (p : Edge) : [off p (2*r), off p (2*r+1)] = (both p).map (84*r+·) := by
    simp [off,col,both] <;> omega
  have h := matching_coverage.map (84*r+·)
  unfold support84 at h
  rw [List.map_flatMap] at h
  simp only [hh]
  have e (a k : Nat) : (List.range k).map (a+·) = List.range' a k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ,List.map_append,ih,List.range'_1_concat]; rfl
  rw [e] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem wideRows (k : Nat) :
    (pairs84.flatMap fun p => (List.range (2*k)).map (off p)).Perm (List.range' 0 (84*k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,List.range_succ,List.range_succ,
      show 84*k+84 = 84*k+84 from rfl,← List.range'_append_1,Nat.zero_add]
    simp only [List.map_append,List.map_cons,List.map_nil, List.append_assoc,List.cons_append,List.nil_append]
    exact (distribute pairs84 (fun p => (List.range (2*k)).map (off p))
      (fun p => [off p (2*k), off p (2*k+1)])).trans (ih.append (wideRow k))

abbrev Tag := Edge × Piece
def tags : List Tag := pairs84.flatMap fun p => pieces.map (p,·)
def view (n : Nat) (f : Piece → List Nat) (u : Tag) := (f u.2).map (label n u.1)
set_option maxHeartbeats 1500000 in
theorem ends (n : Nat) (u : Tag) (hu : u ∈ tags) :
    (view (n+6720) full u).head? = (view n old u).head? ∧
    (view (n+6720) full u).getLast? = (view n old u).getLast? := by
  simp only [tags,List.mem_flatMap,List.mem_map] at hu
  obtain ⟨p,_,t,ht,rfl⟩ := hu
  have h := ends_ok t ht
  simp [view,h.1,h.2,Option.map_map,Function.comp_def,shiftLabel]

set_option maxHeartbeats 1500000 in
theorem down (n k : Nat) :
    ((List.range' 0 k).map (fun i => n+k-i)).Perm (List.range' (1+n) k) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [List.range'_succ,List.map_cons,List.range'_1_concat]
    have e : (List.range' (0+1) k).map (fun i => n+k.succ-i) =
        (List.range' 0 k).map (fun i => n+k-i) := by
      have l (a b : Nat) : List.range' (a+1) b = (List.range' a b).map (·+1) := by
        induction b with
        | zero => rfl
        | succ b ih =>
          rw [List.range'_1_concat,List.range'_1_concat,List.map_append,ih]
          simp; omega
      rw [l,List.map_map]
      apply List.map_congr_left
      intro i _
      simp; omega
    rw [e,show n+k.succ-0 = 1+n+k by omega]
    exact (List.Perm.cons _ ih).trans (List.perm_append_comm (l₁ := [_]))

set_option maxHeartbeats 1500000 in
theorem newLabels (n : Nat) :
    (pairs84.flatMap fun p => (List.range 160).map (label (n+6720) p)).Perm
      (List.range' (1+n) 6720) := by
  have h := (wideRows 80).map (fun i => n+6720-i)
  simp only [List.map_flatMap,List.map_map] at h
  exact h.trans (down n 6720)

set_option maxHeartbeats 1500000 in
theorem vertices (n : Nat) :
    (tags.flatMap (view (n+6720) full)).Perm
      (tags.flatMap (view n old) ++ List.range' (1+n) 6720) := by
  simp only [tags,List.flatMap_assoc,List.flatMap_map,view]
  apply List.Perm.trans _ ((List.Perm.refl _).append (newLabels n))
  apply List.Perm.trans _ (distribute _ _ _)
  apply pointwise
  intro p _
  have h := code_coverage.map (label (n+6720) p)
  simp only [List.map_append,List.map_map,List.map_flatMap,Function.comp_def,shiftLabel] at h
  exact h
end Sun

/- Total internal weight before and after expanding the cap. -/
namespace Sun
def decode (p : Edge) (e : Nat × Nat) : Edge := (off p e.1,off p e.2)
set_option maxHeartbeats 2000000 in
theorem enc_place (p : Edge) (a b : Nat) (r : Bool) (es : List Edge)
    (h : ∀ e ∈ es, 0 ≤ e.1 ∧ 0 ≤ e.2) :
    (enc a (2*b) r es).map (decode p) = place (off p a) (84*(b:Int)) r es := by
  have g (i : Int) (hi : 0 ≤ i) : (off p (a+2*b*i.toNat) : Int) =
      (off p a : Int) + 84*(b:Int)*i := by
    rw [Nat.mul_assoc]
    have z : (↑(b*i.toNat) : Int) = (b:Int)*i := by simp [show max i 0 = i by omega]
    rw [Int.mul_assoc,← z]
    generalize b*i.toNat = t
    unfold off col
    split <;> split <;> omega
  unfold enc place
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨u,v⟩ he
  obtain ⟨h1,h2⟩ := h _ he
  cases r <;> simp [decode,g _ h1,g _ h2]
set_option maxHeartbeats 2000000 in
theorem band_ok (p : Edge) (d : Nat) : Neutral ((band d).map (decode p)) := by
  rw [band,List.map_flatMap]
  apply Neutral.collect
  intro i
  rw [enc_place p (d+i) 5 _ moves (by decide +kernel)]
  exact moves_ok.atPlace _ _ _

set_option maxHeartbeats 2000000 in
theorem horizontal_ok : Neutral (pairs84.flatMap fun p => horizontals.map (decode p)) := by
  have perm := transposeList pairs84 rows (fun p i =>
    [decode p (if backwards i then (2*i+1,2*i) else (2*i,2*i+1))])
  simp only [← List.map_eq_flatMap] at perm
  unfold horizontals
  simp only [List.map_map,Function.comp_def]
  intro x s
  rw [mass_perm _ _ perm]
  suffices h : Neutral (rows.flatMap fun i => pairs84.map fun p =>
      decode p (if backwards i then (2*i+1,2*i) else (2*i,2*i+1))) from h x s
  apply Neutral.collect
  intro i
  have eq : (pairs84.map fun p => decode p (if backwards i then (2*i+1,2*i) else (2*i,2*i+1))) =
      place (84*(i:Int)) 1 (backwards i) pairs84 := by
    apply List.map_congr_left
    rintro ⟨a,b⟩ hp
    have hh := pairBounds _ hp
    simp only at hh
    cases backwards i <;> simp [decode,off,col] <;> omega
  rw [eq]
  exact pairs_ok.atPlace _ _ _

def valid (E : List (Nat × Nat)) := Neutral (pairs84.flatMap fun p => E.map (decode p))
set_option maxHeartbeats 2000000 in
theorem valid.add {E F} (a : valid E) (b : valid F) : valid (E++F) := by
  unfold valid
  simp only [List.map_append]
  intro x s
  rw [mass_perm _ _ (distribute pairs84 (fun p => E.map (decode p)) (fun p => F.map (decode p)))]
  exact Neutral.join a b x s

set_option maxHeartbeats 2000000 in
theorem short_valid : valid shortEdges := by
  unfold shortEdges
  apply valid.add
  · apply valid.add
    · exact horizontal_ok
    · apply Neutral.collect
      intro p
      rw [enc_place p 0 1 false links (by decide +kernel)]
      exact links_ok.atPlace _ _ _
  · apply Neutral.collect
    intro p
    rw [enc_place p 1 1 true links (by decide +kernel)]
    exact links_ok.atPlace _ _ _
set_option maxHeartbeats 2000000 in
theorem long_valid : valid longEdges := by
  unfold longEdges
  exact (short_valid.add (Neutral.collect _ _ fun p => band_ok p 0)).add
    (Neutral.collect _ _ fun p => band_ok p 80)

set_option maxHeartbeats 2000000 in
theorem read_offsets (n : Nat) (p : Edge) (l : List Nat) (h : ∀ i ∈ l, off p i ≤ n) :
    offsets n (l.map (label n p)) = (adjacent l).map (decode p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      have ha := h a (by simp)
      have hb := h b (by simp)
      rw [List.map_cons,List.map_cons,offsets,adjacent,List.map_cons]
      have tail := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
      rw [List.map_cons] at tail
      rw [tail]
      simp only [decode,label, List.cons.injEq,Prod.mk.injEq]
      simp <;> omega

def inside {α : Type} (n : Nat) (f : α → List Nat) (l : List α) :=
  mass ((n:Int):Rat) 1 (l.flatMap fun a => offsets n (f a))

set_option maxHeartbeats 2000000 in
theorem weight (n k : Nat) (hn : 84*k ≤ n) (f : Piece → List Nat)
    (hb : ∀ t ∈ pieces, ∀ i ∈ f t, i < 2*k) (E : List (Nat × Nat))
    (hp : (pieces.flatMap fun t => adjacent (f t)).Perm E) (hv : valid E) :
    inside n (view n f) tags = 0 := by
  unfold inside tags view
  simp only [List.flatMap_assoc,List.flatMap_map]
  apply Eq.trans _ (hv (n:Int) 1)
  apply mass_perm
  apply pointwise
  intro p h
  apply List.Perm.trans _ (hp.map (decode p))
  rw [List.map_flatMap]
  apply pointwise
  intro t ht
  rw [read_offsets n p (f t) (fun i hi => Nat.le_trans
    (Nat.le_of_lt (off_bound p h i k (hb t ht i hi))) hn)]

set_option maxHeartbeats 2000000 in
theorem old_zero (n : Nat) (hn : 2940 ≤ n) : inside n (view n old) tags = 0 :=
  weight n 35 hn old (fun t ht => (bounds_ok t ht).1) _ short_ok short_valid
set_option maxHeartbeats 2000000 in
theorem full_zero (n : Nat) (hn : 2940 ≤ n) : inside (n+6720) (view (n+6720) full) tags = 0 :=
  weight (n+6720) 115 (by omega) full (fun t ht => (bounds_ok t ht).2) _ long_ok long_valid
end Sun

/- Substitution into an arbitrary ordering of paths and singleton labels. -/
namespace Sun

def joinCost : Option Nat → Option Nat → Rat
  | some a, some b => 1 / (gap a b : Rat)
  | _,_ => 0

set_option maxHeartbeats 2000000 in
theorem total_append (l r : List Nat) :
    total (l++r) = total l + total r + joinCost l.getLast? r.head? := by
  induction l with
  | nil => simp [total,joinCost,Rat.zero_add,Rat.add_zero]
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => simp [total,joinCost,Rat.zero_add]
      | cons b t =>
        simp only [List.cons_append,List.nil_append, total,List.getLast?_singleton,
          List.head?_cons,joinCost]
        grind
    | cons b t =>
      rw [List.cons_append,List.cons_append,total,total]
      rw [List.cons_append] at ih
      rw [ih, List.getLast?_cons_cons]
      grind

def sameEnds (l r : List Nat) := l.head? = r.head? ∧ l.getLast? = r.getLast?
set_option maxHeartbeats 2000000 in
theorem route_cost {α : Type} (n m : Nat) (f g : α → List Nat) (l : List α)
    (h : ∀ a ∈ l, sameEnds (f a) (g a)) :
    sameEnds (l.flatMap f) (l.flatMap g) ∧
    total (l.flatMap f) + inside m g l = total (l.flatMap g) + inside n f l := by
  induction l with
  | nil => exact ⟨⟨rfl,rfl⟩,rfl⟩
  | cons a l ih =>
    obtain ⟨⟨hh,ht⟩,eq⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    obtain ⟨ha,hb⟩ := h a (by simp)
    rw [List.flatMap_cons,List.flatMap_cons]
    constructor
    · simp [sameEnds,List.head?_append,List.getLast?_append,hh,ht,ha,hb]
    · unfold inside at *
      rw [total_append,total_append,List.flatMap_cons,List.flatMap_cons,mass_append,mass_append,
        offsets_total (m:Int),offsets_total (n:Int),hb,hh]
      grind

abbrev Item := Nat ⊕ Tag
def readItem (n : Nat) (f : Piece → List Nat) : Item → List Nat
  | .inl x => [x]
  | .inr u => view n f u
def inventory (s : List Nat) : List Item := s.map Sum.inl ++ tags.map Sum.inr
def Route (n : Nat) (l : List Item) := (∃ s, l.Perm (inventory s)) ∧
    Witness n (l.flatMap (readItem n old))

set_option maxHeartbeats 2000000 in
theorem read_inventory (n : Nat) (f : Piece → List Nat) (s : List Nat) :
    (inventory s).flatMap (readItem n f) = s ++ tags.flatMap (view n f) := by
  simp [inventory,List.flatMap_map,readItem]
set_option maxHeartbeats 2000000 in
theorem inside_inventory (n : Nat) (f : Piece → List Nat) (s : List Nat)
    (l : List Item) (h : l.Perm (inventory s)) :
    inside n (readItem n f) l = inside n (view n f) tags := by
  unfold inside
  rw [mass_perm _ _ (h.flatMap_right _)]
  simp [inventory,List.flatMap_map,readItem,offsets]
  have nils : (s.flatMap fun _ => ([] : List Edge)) = [] := by induction s <;> simp_all
  rw [nils,List.nil_append]

set_option maxHeartbeats 2000000 in
theorem enlarge (n : Nat) (hn : 2940 ≤ n) (l : List Item) (hr : Route n l) :
    Witness (n+6720) (l.flatMap (readItem (n+6720) full)) := by
  obtain ⟨⟨s,h⟩,hp,ho,hz⟩ := hr
  have e : ∀ a ∈ l, sameEnds (readItem n old a) (readItem (n+6720) full a) := by
    intro a ha
    have hm := h.mem_iff.mp ha
    cases a with
    | inl x => exact ⟨rfl,rfl⟩
    | inr u =>
      simp [inventory] at hm
      exact ⟨(ends n u hm).1.symm,(ends n u hm).2.symm⟩
  obtain ⟨⟨hh,hl⟩,eq⟩ := route_cost n (n+6720) _ _ _ e
  refine ⟨?_,?_,?_⟩
  · apply (h.flatMap_right _).trans
    rw [read_inventory,← List.range'_append_1]
    have g := (h.flatMap_right _).symm.trans hp
    rw [read_inventory] at g
    apply List.Perm.trans _ (g.append_right _)
    rw [List.append_assoc]
    exact (vertices n).append_left _
  · simp only [List.headD_eq_head?_getD,List.getLastD_eq_getLast?,hh,hl] at ho ⊢
    exact ho
  · rw [inside_inventory _ _ _ _ h,inside_inventory _ _ _ _ h,
        full_zero n hn,old_zero n hn,hz,Rat.add_zero,Rat.add_zero] at eq
    exact eq.symm

def singles (n : Nat) (p : Edge) (codes : List Nat) : List Item :=
  (codes.map (label n p)).map Sum.inl
def rewriteItem (n : Nat) : Item → List Item
  | .inl x => [.inl x]
  | .inr u => singles (n+6720) u.1 u.2.1 ++ [.inr u] ++ singles (n+6720) u.1 u.2.2.2
set_option maxHeartbeats 2000000 in
theorem rewrite_eq (n : Nat) (l : List Item) :
    ((l.flatMap (rewriteItem n)).flatMap (readItem (n+6720) old)) =
    l.flatMap (readItem (n+6720) full) := by
  rw [List.flatMap_assoc]
  congr 1
  funext a
  cases a with
  | inl x => simp [rewriteItem,readItem]
  | inr u =>
    simp [rewriteItem,singles,List.flatMap_map,readItem,view,full,← List.map_eq_flatMap]
def extras (n : Nat) (u : Tag) := (u.2.1 ++ u.2.2.2).map (label (n+6720) u.1)
set_option maxHeartbeats 2000000 in
theorem retained (n : Nat) (l : List Item) (s : List Nat) (h : l.Perm (inventory s)) :
    (l.flatMap (rewriteItem n)).Perm (inventory (s ++ tags.flatMap (extras n))) := by
  apply (h.flatMap_right _).trans
  unfold inventory
  rw [List.flatMap_append,List.flatMap_map,List.flatMap_map,List.map_append,List.append_assoc,
      List.map_flatMap]
  have he : (s.flatMap fun x => rewriteItem n (Sum.inl x)) = s.map Sum.inl := by
    simp [rewriteItem,List.map_eq_flatMap]
  rw [he]
  apply List.Perm.append_left
  apply List.Perm.trans _ (distribute tags (fun u => (extras n u).map Sum.inl)
    (fun u => [Sum.inr u]) |>.trans (by simp [← List.map_eq_flatMap]))
  apply pointwise
  intro u _
  simp only [rewriteItem,extras,singles,List.map_append]
  exact exchange _ _ _

set_option maxHeartbeats 2000000 in
theorem step6720 (n : Nat) (hn : 2940 ≤ n) (l : List Item) (h : Route n l) :
    Route (n+6720) (l.flatMap (rewriteItem n)) := by
  refine ⟨?_,?_⟩
  · obtain ⟨s,hs⟩ := h.1
    exact ⟨_,retained n l s hs⟩
  · rw [rewrite_eq]
    exact enlarge n hn l h

def Seed (n : Nat) := ∃ l, Route n l
set_option maxHeartbeats 2000000 in
theorem from_seed (m : Nat) (hm : 2940 ≤ m) (h : Seed m) (t : Nat) :
    Good (m+6720*t) := by
  suffices s : Seed (m+6720*t) by
    obtain ⟨l,hl⟩ := s
    exact ⟨_,hl.2⟩
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨l,hl⟩ := ih
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ⟨_,step6720 _ (by omega) l hl⟩

set_option maxHeartbeats 2000000 in
theorem finite_reduction
    (small : ∀ m, 8 ≤ m → m < 6000 → Good m)
    (bases : ∀ m, 6000 ≤ m → m < 12720 → Seed m)
    (n : Nat) (hn : 8 ≤ n) : Good n := by
  apply lift_all Seed small bases _ _ n hn
  · rintro m hm ⟨l,hl⟩
    exact ⟨_,step6720 _ (by omega) l hl⟩
  · rintro m _ ⟨l,hl⟩
    exact ⟨_,hl.2⟩
end Sun

/- Bijection on Fin n and the sum indexed by positions. -/
namespace Sun
def entry (p : List Nat) (i : Nat) := p[i]?.getD 0
def term (v : Nat → Nat) (i : Nat) : Rat :=
  1 / ((v i : Rat)^2 - (v (i+1) : Rat)^2)
theorem indexed (l : List Nat) :
    ((List.range (l.length-1)).map (term (entry l))).sum = total l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      have e : term (entry (a::b::t)) 0 = 1 / (gap a b : Rat) := by
        change 1 / ((a:Rat)^2 - (b:Rat)^2) = _
        simp only [gap,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
        grind
      have tail : term (entry (a::b::t)) ∘ Nat.succ = term (entry (b::t)) := by
        funext i
        simp [term,entry]
      simp only [List.length_cons,Nat.add_sub_cancel] at ih ⊢
      rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,tail,e,ih,total]

def valAt {n : Nat} (f : Fin n → Fin n) (i : Nat) : Nat :=
  if h : i < n then (f ⟨i,h⟩).val+1 else 0

def IndexedGood (n : Nat) := ∃ f : Fin n → Fin n,
    (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j) ∧
    valAt f 0 < valAt f (n-1) ∧
    ((List.range (n-1)).map (term (valAt f))).sum = 0

theorem toIndexed (n : Nat) (h : Good n) : IndexedGood n := by
  obtain ⟨p,hp,ho,hz⟩ := h
  have len := hp.length_eq
  rw [List.length_range'] at len
  have bounds (i : Nat) (hi : i < p.length) : 1 ≤ p[i] ∧ p[i] ≤ n := by
    obtain ⟨k,hk,e⟩ := List.mem_range'.mp (hp.mem_iff.mp (List.getElem_mem hi))
    omega
  let f : Fin n → Fin n := fun i =>
    ⟨p[i.val]'(by omega) - 1, by have := bounds i.val (by omega); omega⟩
  have eq : valAt f = entry p := by
    funext i
    unfold valAt entry
    split
    · have := bounds i (by omega)
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [f,Option.getD_some]
      omega
    · rw [List.getElem?_eq_none (by omega)]
      rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i j e
    have a := bounds i.val (by omega)
    have b := bounds j.val (by omega)
    have g := congrArg Fin.val e
    simp only [f] at g
    have q : p[i.val]'(by omega) = p[j.val]'(by omega) := by omega
    have nd := hp.nodup_iff.mpr (List.nodup_range' _)
    have u := congrArg (fun x => p.idxOf x) q
    simp only [nd.idxOf_getElem] at u
    exact Fin.ext u
  · intro j
    have m : j.val+1 ∈ p := hp.mem_iff.mpr (List.mem_range'.mpr ⟨j.val,j.isLt,by omega⟩)
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem m
    refine ⟨⟨i,by omega⟩,Fin.ext ?_⟩
    simp [f,e]
  · rw [eq,← len]
    simp only [List.headD_eq_head?_getD,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,
      List.head?_eq_getElem?] at ho
    exact ho
  · rw [eq,← len,indexed,hz]
end Sun


namespace Sun
def tagAt (i : Nat) : Tag := (pairs84[i/25]?.getD (0,0), pieces[i%25]?.getD ([],[],[]))
def itemAt (i : Nat) : Item := if i < 1050 then .inr (tagAt i) else .inl (i-1050)
set_option maxRecDepth 24000 in
theorem index_tags : (List.range 1050).map tagAt = tags := by decide +kernel
end Sun

namespace Sun
theorem permByCover (a b : List Nat) (nd : b.Nodup) (hlen : a.length = b.length)
    (hc : b ⊆ a) : a.Perm b := by
  induction b generalizing a with
  | nil =>
    rw [List.length_nil] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen]
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    have h := hc (List.mem_cons_self ..)
    apply (List.perm_cons_erase h).trans
    apply List.Perm.cons
    apply ih _ ht
    · rw [List.length_erase_of_mem h,hlen,List.length_cons,Nat.add_sub_cancel]
    · intro y hy
      have ne : y ≠ x := by intro e; exact hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (hc (List.mem_cons_of_mem x hy))

def bits : List Nat → Nat
  | [] => 0
  | x::t => (1 <<< x) ||| bits t

theorem memberBit (l : List Nat) (i : Nat) : (bits l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons x l ih => simp [bits,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]; grind

def cover (a n : Nat) (l : List Nat) : Bool :=
  (l.length == n) && (bits l == ((1 <<< n)-1) <<< a)
theorem covered {a n : Nat} {l : List Nat} (h : cover a n l = true) :
    l.Perm (List.range' a n) := by
  simp only [cover,Bool.and_eq_true,beq_iff_eq] at h
  apply permByCover _ _ (List.nodup_range' _)
  · rw [List.length_range',h.1]
  intro i hi
  rw [List.mem_range'_1] at hi
  rw [← memberBit,h.2,Nat.testBit_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

end Sun
namespace Sun
def unitD : Nat := 17734003261542334012670424000
def penalty : Nat := 340282366920938463463374607431768211456
def fee (x y : Nat) : Nat :=
  let a := x*x-y*y
  let b := y*y-x*x
  unitD + unitD / a - unitD / b + penalty * (unitD % (a+b))
def charge (x y : Nat) : Rat := 1 / (gap x y : Rat)

set_option maxHeartbeats 3000000 in
theorem legal (x y : Nat) (h : fee x y < penalty) :
    (fee x y : Rat) = (unitD:Rat) + charge x y * (unitD:Rat) := by
  have r : unitD % (x*x-y*y+(y*y-x*x)) = 0 := by
    apply Classical.byContradiction
    intro hn
    have t := Nat.mul_le_mul_left penalty (show 1 ≤ unitD % (x*x-y*y+(y*y-x*x)) by omega)
    simp only [fee] at h
    simp only [Nat.mul_one] at t
    omega
  have eq (a : Nat) (e : unitD % a = 0) : ((unitD / a : Nat) : Rat) * (a:Rat) = (unitD:Rat) := by
    rw [← Rat.natCast_mul,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero e)]
  have pos : (unitD:Rat) ≠ 0 := by decide +kernel
  have g : (gap x y : Rat) = ((x*x:Nat):Rat) - ((y*y:Nat):Rat) := by
    simp [gap,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul]
  simp only [fee,charge]
  rw [r,Nat.mul_zero,Nat.add_zero,g]
  rcases Nat.le_total (y*y) (x*x) with le|le
  · rw [Nat.sub_eq_zero_of_le le,Nat.add_zero] at r
    rw [Nat.sub_eq_zero_of_le le,Nat.div_zero,Nat.sub_zero,Rat.natCast_add]
    have v := eq _ r
    have d : ((x*x-y*y:Nat):Rat) = ((x*x:Nat):Rat) - ((y*y:Nat):Rat) := by
      have c := congrArg (fun i : Nat => (i:Rat)) (Nat.sub_add_cancel le)
      rw [Rat.natCast_add] at c
      grind
    rw [← d]
    have ne : ((x*x-y*y:Nat):Rat) ≠ 0 := by intro h0; rw [h0,Rat.mul_zero] at v; exact pos v.symm
    conv => rhs; rhs; rhs; rw [← v]
    rw [Rat.mul_comm (↑(unitD / (x*x-y*y)) : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel ne, Rat.one_mul]
  · rw [Nat.sub_eq_zero_of_le le,Nat.zero_add] at r
    rw [Nat.sub_eq_zero_of_le le,Nat.div_zero,Nat.add_zero]
    have v := eq _ r
    have d : ((x*x:Nat):Rat) - ((y*y:Nat):Rat) = -((y*y-x*x:Nat):Rat) := by
      have c := congrArg (fun i : Nat => (i:Rat)) (Nat.sub_add_cancel le)
      rw [Rat.natCast_add] at c
      grind
    rw [d]
    have ne : -((y*y-x*x:Nat):Rat) ≠ 0 := by grind
    have vv : (-((unitD / (y*y-x*x):Nat):Rat)) * (-((y*y-x*x:Nat):Rat)) = (unitD:Rat) := by grind
    have c := congrArg (fun i : Nat => (i:Rat)) (Nat.sub_add_cancel (Nat.div_le_self unitD (y*y-x*x)))
    rw [Rat.natCast_add] at c
    conv => rhs; rhs; rhs; rw [← vv]
    rw [Rat.mul_comm (-((unitD / (y*y-x*x):Nat):Rat)), ← Rat.mul_assoc, Rat.div_mul_cancel ne, Rat.one_mul]
    grind

def bill (f g : Nat → Nat) : List Nat → Nat
  | x::y::t => fee (g x) (f y) + bill f g (y::t)
  | _ => 0

def testPath (a k : Nat) (f g : Nat → Nat) (l : List Nat) :=
  cover a k l && decide (f (l.headD 0) < g (l.getLastD 0)) && (bill f g l == unitD*(k-1))
end Sun
namespace Sun
def Ports (l : List Nat) (F : Nat → List Nat) (f g : Nat → Nat) :=
  ∀ x ∈ l, (F x).head? = some (f x) ∧ (F x).getLast? = some (g x)

set_option maxHeartbeats 3000000 in
theorem work (n : Nat) (F : Nat → List Nat) (f g : Nat → Nat) (l : List Nat)
    (p : Ports l F f g) (h : bill f g l < penalty) :
    (bill f g l : Rat) + inside n F l * (unitD:Rat) =
      (unitD:Rat) * ((l.length-1:Nat):Rat) + total (l.flatMap F) * (unitD:Rat) := by
  induction l with
  | nil => simp [bill,total,inside,mass,Rat.zero_mul,Rat.mul_zero]
  | cons x t ih =>
    obtain ⟨_,hx⟩ := p x (by simp)
    cases t with
    | nil =>
      simp only [inside,List.flatMap_singleton,offsets_total,bill,List.length_singleton]
      simp [Rat.mul_zero,Rat.zero_add]
    | cons y t =>
      rw [bill] at h
      specialize ih (fun z hz => p z (List.mem_cons_of_mem x hz)) (by omega)
      have head : ((y::t).flatMap F).head? = some (f y) := by
        rw [List.flatMap_cons,List.head?_append,(p y (by simp)).1]
        rfl
      unfold inside at *
      rw [bill,Rat.natCast_add,legal _ _ (by omega),List.flatMap_cons,mass_append,
        offsets_total,List.flatMap_cons (f := F),total_append,hx,head]
      simp only [List.length_cons,Nat.add_sub_cancel,Rat.natCast_add,show ((1:Nat):Rat) = 1 by rfl,joinCost,charge] at *
      grind

set_option maxHeartbeats 3000000 in
theorem pathSound (n a k : Nat) (hk : 0 < k) (lim : k ≤ 13000)
    (l : List Nat) (F : Nat → List Nat) (f g : Nat → Nat)
    (p : Ports l F f g) (hz : inside n F l = 0)
    (hp : (l.flatMap F).Perm (List.range' 1 n))
    (test : testPath a k f g l = true) : Witness n (l.flatMap F) := by
  simp only [testPath,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  have len : l.length = k := by simpa using (covered test.1.1).length_eq
  refine ⟨hp,?_,?_⟩
  · have ends (s : List Nat) (hs : s ≠ []) (ps : Ports s F f g) :
        (s.flatMap F).head? = some (f (s.headD 0)) ∧
        (s.flatMap F).getLast? = some (g (s.getLastD 0)) := by
      induction s with
      | nil => contradiction
      | cons x t ih =>
        rw [List.flatMap_cons,List.head?_append,List.getLast?_append,
          (ps x (by simp)).1,(ps x (by simp)).2]
        refine ⟨rfl,?_⟩
        cases t with
        | nil => rfl
        | cons y t =>
          rw [(ih (by simp) (fun z h => ps z (List.mem_cons_of_mem _ h))).2]
          simp [List.getLastD_eq_getLast?]
    have e := ends l (by intro he; simp [he] at len; omega) p
    rw [List.headD_eq_head?_getD,List.getLastD_eq_getLast?,e.1,e.2]
    exact test.1.2
  · have b : bill f g l < penalty := by
      rw [test.2]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left unitD (show k-1 ≤ 13000 by omega)) (by decide +kernel)
    have eq := work n F f g l p b
    rw [hz,len,test.2,Rat.natCast_mul,Rat.zero_mul,Rat.add_zero] at eq
    have d : (unitD:Rat) ≠ 0 := by decide +kernel
    apply (Rat.mul_eq_zero.mp (show total (l.flatMap F) * (unitD:Rat) = 0 from ?_)).resolve_right d
    grind

set_option maxHeartbeats 3000000 in
theorem ordinaryFast (n : Nat) (hn : 0 < n) (lim : n ≤ 13000) (l : List Nat)
    (test : testPath 1 n id id l = true) : Good n := by
  have h := test
  simp only [testPath,Bool.and_eq_true] at h
  refine ⟨_,pathSound n 1 n hn lim l (fun i => [i]) id id (fun i _ => ⟨rfl,rfl⟩) ?_ ?_ test⟩
  · unfold inside
    have e : (l.flatMap fun i => offsets (n:Int) [i]) = [] := by
      clear h test
      induction l <;> simp_all [offsets]
    rw [e]; rfl
  · rw [List.flatMap_singleton']
    exact covered h.1.1
end Sun
namespace Sun
def leftTab : Nat := 0xb72b1aacaa72a2282a7d278272a6da68662e5de5865364e248a43a3e239219a1420f209a04ab6db1fac5a77a1d8257d777d72f6d56816335d958b5314dd48f4353e738d1951470ed09f045b6ab22ac2a7aa1a8227da77a7326d267e6365d658e52e4da4924323ea38a19214a0ea0a2042b65b0dabda65a1581d7c577571d6cd6796215d15795294d547d42d3d538518d1350e508d03db5eb14ab6a6ca0e8167cc76e7246c66726285ca5805224ce4844263dc37e18613c0de094036b5db15ab5a6da0d8157cd76d7256c56716295c95815214cd4854253dd37d18513d0dd095035b57b1baafa73a0780f7d376772b6bf66b62f5c358751b4c748b41f3e337717f1430d709b02fb4fb23aa7a7b9ff8077db75f7336b76636375bb58f5134bf4934173eb36f17714b0cf0a3027b66afeabea56a1681e7b677670e6ce67a6125d256a52a4d646e42e3c638618e1260e607e03eb4db17aa5a6f9fd8057cf75d7276b566162b5b95835114bd4874153df36d17513f0cd097025b70af4ac8a4ca208287ac7807046d86846085dc5605344e04644383bc39019811c0f0074048b47b1da9fa759f77ff7d575772d6af65b6315b358950b4b748d40f3e536716f1450c709d01fb40b24a98a7c9f07f87dc7507346a86546385ac5905044b04944083ec36016814c0c00a4018b5aaf6ab2a4ea0a8127ae76a7066c266e60a5c656251e4ca4664223be37a18211e0da076032b44b0ca9ca649f47fc7c475471c6ac6586205b05785084b447c40c3d436416c1340c408c01cb2fb21a87a799df7e77d973f73169764363559b58d4f349f4913f73e934f1571490af0a1007b2ab26a82a7e9da7e27de73a73669263e63a5965924ee49a4963f23ee34a15214e0aa0a6002b62b04abaa5ca1281a7bc7727146ca6766185ce5705264d247442a3cc38218a12c0e208403ab53b13aaba6ba0380b7cb7637236bb6676275bf57f5174c348341b3db37317b13b0d309302bb4eb18aa6a709fe8067d075e7286b666262c5ba5845124be4884163e036e1761400ce098026b3fb27a97a7f9ef7f77df74f7376a765363b5ab5935034af4974073ef35f16714f0bf0a7017b31ae1a89a399e17e97997416f16996455f559d54d4f54a14513f93a93511591090b1061009b36adca8ea349e67ee7947466ec69e64a5f05a25484fa4a644c3fe3a435615e1040b605c00eb39ad9a91a319e97f17917496e96a164d5ed5a55454fd4a94494013a13591611010b9059011b3eaeea96a469ee7f67a674e6fe6a66526025aa55a5024ae45e4063b635e1661160be06e016b45ae7a9da3f9f57fd79f7556f76ad6595fb5b15535094b545740d3af36516d10f0c506701db46ae6a9ea3e9f67fe79e7566f66ae65a5fa5b255250a4b645640e3ae36616e10e0c606601eb4cae0aa4a389fc80479875c6f06b46605f45b854c5104bc4504143a836c1741080cc060024b54ad8aaca30a0480c7907646e86bc6685ec5c05445184c444841c3a037417c1000d405802cb3dafda95a559ed7f57b574d70d6a56516115a95695014ad46d4053c535d1651250bd07d015b56ae4aaea3ca0680e79c7666f46be66a5f85c255051a4c645441e3ac37617e10c0d606402eb33b07a8ba5f9e37eb7bf74371769b64761b59f5734f74a34773fb3cf35315b12f0b308700bb5cadeab4a36a0c81479676c6ee6c46705f25c854a5204cc44e4243a637c1841060dc05e034b63ad7abba2fa1381b78f7736e76cb6775eb5cf5435274d344742b39f38318b0ff0e305703bb49b05aa1a5d9f98017bd7597156b165d6195b557150d4b94754113cd36917112d0c9085021b5faefab7a47a0f8177a776f6ff6c76736035cb55b5234cf45f4273b737f1871170df06f037b74adaacca32a2482c7927846ea6dc6885ee5e05465384e444a43c3a239419c1020f405a04cb79ad5ad1a2da2983178d7896e56e168d5e95e554153d4e944544139d3991a10fd0f9055051b41af7a99a4f9f17f97af7517076a965560b5ad5635054b14674093bf36116911f0c1077019b50ae8aa8a40a008087a07606f86b86645fc5bc5545144c04584183b03701781100d0068028b55ae3aada3ba0580d79b7656f36bd6695f75c154f5194c545341d3ab37517d10b0d506302db64ad4abca2ca1481c78c7746e46cc6785e85d05405284d444442c39c38418c0fc0e405403c
def rightTab : Nat := 0xb6eb1eac6a76a1e8267d677e72e6d66826325da58a1464de48e4363e638e1965320ee09e046b73b19acba71a2382b7d17837296db68762d5df5851414e348943b3e139319b5370f309904bb76b16acea6ea2682e7ce7867266de68a62a5e258213e4e648643e3de39619e53a0f609604eb61b11ab9a69a118197c97717216c96756255cd57d1394d14814293d93811895250e1091039b68b0aac0a62a188207c277871a6d067c61e5d45761324d847a4303d238819052c0e808a040b69b09ac1a61a198217c17797196d167d61d5d55751314d94794313d138919152d0e9089041b6fb03ac7a5ba1f8277bb77f7136d76836175db56f12b4df4734373cb38f1975330ef083047b77afbacfa53a2782f7b378770b6df68b60f5e35671234e746b43f3c339719f53b0f707b04fb52b12aaaa6aa0280a7ca7627226ba6666265be57e13a4c248241a3da37217a5160d209202ab6baf9ac3a51a1b8237b177b7096d367f60d5d75651214db4694333c138b19352f0eb079043b48b1caa0a749f88007d475872c6b065c6305b45881444b848c4103e436817050c0c809c020b71af3ac9a4ba218297ab7817036d96856075dd55f11b4e14634393bb3911995350f1073049b78aecad0a44a288307a47886fc6e068c6005e45581144e845c4403b43981a053c0f806c050b4ab06aa2a5e9fa8027be75a7166b265e61a5b657212e4ba4764123ce36a17250e0ca086022b60af0ab8a48a108187a87707006c86746045cc55c1184d04604283b83801885240e0070038b75adbacda33a2582d7937856eb6dd6895ef5e15471034e544b43d3a339519d5390f505b04db7aad6ad2a2ea2a83278e78a6e66e268e5ea5e65420fe4ea44644239e39a1a253e0fa056052b58b0eab0a66a088107c676871e6c066c6225c457a1364c847e4203d637818051c0d808e030b67affabfa57a1781f7b777770f6cf67b6135d356b1274d746f42f3c738718f52b0e707f03fb6cafaac4a52a1c8247b277c70a6d468060e5d85661224dc46a4343c238c1945300ec07a044b7baebad3a43a2b8337a378b6fb6e368f5ff5e75571134eb45b4433b339b1a353f0fb06b053b35adda8da359e57ed7957456ed69d6495f15a15491054a544d3fd3a535515d4f90b505d00db30ae2a88a3a9e07e879a7406f26986445f659c54e10a4a04523f83aa3501584f40b0062008b2dae5a85a3d9dd7e579d73d6f56956415f959955110d49d4553f53ad34d1554f10ad065005b42aeaa9aa429f27fa7a27526fa6aa6565fe5ae5561124b245a40a3b236216a5060c206a01ab3baf1a93a499eb7f37a974b7016a364f6055a755d1194ab4614033b935b1634ff0bb071013b3aaf2a92a4a9ea7f27aa74a7026a264e6065a655e11a4aa4624023ba35a1624fe0ba072012b34af8a8ca509e47ec7b074470869c64860c5a05641204a44683fc3c035415c4f80b407800cb2cb00a84a589dc7e47b873c71069464061459856c12849c4703f43c834c1544f00ac080004b51ae9aa9a41a018097a17616f96b96655fd5bd5551114c14594193b13711795150d1069029b38b02a90a5a9e87f07ba7487126a064c6165a456e12a4a84724003ca3581604fc0b8082010b5badfab3a37a0b81379776b6ef6c366f5f35c754b1074cb44f4233a737b18351f0db05f033b32b08a8aa609e27ea7c074271869a64661c59e5741304a24783fa3d035215a4f60b208800ab2bb0fa83a679db7e37c773b71f69363f62359757b13749b47f3f33d734b1534ef0ab08f003b59af5ab1a4da098117ad7697056c166d6095c556111d4c94654213bd37918151d0d9075031b43b0ba9ba639f37fb7c375371b6ab65761f5af5771334b347b40b3d336316b5070c308b01bb2eb20a86a789de7e67d873e73069664263459a58c14849e4903f63e834e1564f20ae0a0006b29b25a81a7d9d97e17dd73973569163d63959559114d4994953f13ed3491514ed0a90a5001b4baedaa3a459fb8037a575b6fd6b365f6015b75591154bb45d4133b536b17350f0cb06d023b3cafca94a549ec7f47b474c70c6a46506105a85681244ac46c4043c435c1645000bc07c014b37b01a8fa599e77ef7b974771169f64b6155a356d1294a74713ff3c935715f4fb0b708100fb28b10a80a689d87e07c873872069063c62459457c1384984803f03d83481504ec0a8090000
def cell (t i : Nat) := (t >>> (12*i)) % 4096
def tagOffsets (i : Nat) := (old (tagAt i).2).map (off (tagAt i).1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem fixedPorts : ∀ i ∈ List.range 1050, (tagOffsets i).head? = some (cell leftTab i) ∧
    (tagOffsets i).getLast? = some (cell rightTab i) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem fixedCover : ((List.range 1050).flatMap tagOffsets ++ List.range' 2100 420).Perm
    (List.range' 0 2940) := covered (by decide +kernel)

def endAt (t n i : Nat) :=
  if i < 1050 then n - cell t i
  else if i < 1470 then n - (1050+i) else i-1469

def decodeItem (n i : Nat) : Item :=
  if i < 1050 then .inr (tagAt i) else .inl (endAt leftTab n i)
def row (n i : Nat) := readItem n old (decodeItem n i)

theorem onTag (n i : Nat) (hi : i < 1050) :
    row n i = (tagOffsets i).map (n-·) := by
  simp [row,decodeItem,hi,readItem,view,tagOffsets,List.map_map,label,Function.comp_def]
theorem rowEnds (n : Nat) (l : List Nat) :
    Ports l (row n) (endAt leftTab n) (endAt rightTab n) := by
  intro i _
  by_cases h : i < 1050
  · have t := fixedPorts i (List.mem_range.mpr h)
    simp [onTag n i h,List.head?_map,List.getLast?_map,t.1,t.2,endAt,h]
  · simp [row,decodeItem,h,readItem,endAt]
end Sun
namespace Sun

def pad (n : Nat) := (List.range' 2100 420).map (n-·)
def rest (n : Nat) := List.range' 1 (n-2940)
set_option maxHeartbeats 3000000 in
theorem item_perm (n : Nat) (hn : 2940 ≤ n) (l : List Nat)
    (h : cover 0 (n-1470) l = true) :
    (l.map (decodeItem n)).Perm (inventory (pad n ++ rest n)) := by
  have r := covered h
  rw [show n-1470 = 1050+420+(n-2940) by omega,← List.range'_append_1,
    ← List.range'_append_1,Nat.zero_add,Nat.zero_add,← List.range_eq_range'] at r
  apply (r.map _).trans
  rw [List.map_append,List.map_append]
  have a : (List.range 1050).map (decodeItem n) = tags.map Sum.inr := by
    rw [← index_tags,List.map_map]
    apply List.map_congr_left
    intro i hi
    simp [decodeItem,List.mem_range.mp hi]
  have b : (List.range' 1050 420).map (decodeItem n) = (pad n).map Sum.inl := by
    unfold pad
    rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map,List.map_map,List.map_map]
    apply List.map_congr_left
    intro i hi
    have e := List.mem_range.mp hi
    simp [decodeItem,endAt,show ¬1050+i < 1050 by omega,show 1050+i < 1470 by omega,← Nat.add_assoc]
  have c : (List.range' (1050+420) (n-2940)).map (decodeItem n) = (rest n).map Sum.inl := by
    unfold rest
    rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map,List.map_map]
    apply List.map_congr_left
    intro i _
    simp [decodeItem,endAt,show ¬1470+i < 1050 by omega,show ¬1470+i < 1470 by omega]
    omega
  rw [a,b,c,List.append_assoc,inventory,List.map_append]
  exact List.perm_append_comm

set_option maxHeartbeats 3000000 in
theorem tag_list (n : Nat) : tags.flatMap (view n old) =
    ((List.range 1050).flatMap tagOffsets).map (n-·) := by
  rw [← index_tags,List.flatMap_map,List.map_flatMap]
  simp [view,tagOffsets,List.map_map,Function.comp_def]
  rfl
set_option maxHeartbeats 3000000 in
theorem row_perm (n : Nat) (hn : 2940 ≤ n) (l : List Nat)
    (p : (l.map (decodeItem n)).Perm (inventory (pad n ++ rest n))) :
    (l.flatMap (row n)).Perm (List.range' 1 n) := by
  have r := p.flatMap_right (readItem n old)
  rw [List.flatMap_map,read_inventory,tag_list] at r
  apply r.trans
  have h := fixedCover.map (n-·)
  rw [List.map_append] at h
  have d := down (n-2940) 2940
  rw [Nat.sub_add_cancel hn] at d
  have g := h.trans d
  have a := (List.Perm.refl (rest n)).append g
  rw [rest,List.range'_append_1,Nat.sub_add_cancel hn] at a
  apply List.Perm.trans _ a
  rw [← List.append_assoc]
  exact (List.perm_append_comm.append_right _).trans (exchange _ _ _)

def checkSeed (n : Nat) (l : List Nat) :=
  testPath 0 (n-1470) (endAt leftTab n) (endAt rightTab n) l

set_option maxHeartbeats 3000000 in
theorem packedSeed (n : Nat) (hn : 2940 ≤ n) (lim : n ≤ 12719) (l : List Nat)
    (test : checkSeed n l = true) : Seed n := by
  have h := test
  simp only [checkSeed,testPath,Bool.and_eq_true] at h
  have p := item_perm n hn l h.1.1
  refine ⟨_,⟨_,p⟩,?_⟩
  rw [List.flatMap_map]
  apply pathSound n 0 (n-1470) (by omega) (by omega) l (row n)
    _ _ (rowEnds n l) _ (row_perm n hn l p) test
  have z := (inside_inventory n old _ _ p).trans (old_zero n hn)
  unfold inside at z
  rw [List.flatMap_map] at z
  exact z
end Sun
namespace Sun
def extractAt (width w i : Nat) :=
  Nat.land (Nat.shiftRight w (Nat.mul width i)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def feeN (x y : Nat) : Nat :=
 let a := Nat.sub (Nat.mul x x) (Nat.mul y y)
 let b := Nat.sub (Nat.mul y y) (Nat.mul x x)
 Nat.add (Nat.sub (Nat.add unitD (Nat.div unitD a)) (Nat.div unitD b)) (Nat.mul penalty (Nat.mod unitD (Nat.add a b)))

def endpoint (table n i : Nat) :=
  bif Nat.ble 1470 i then Nat.sub i 1469
  else bif Nat.ble 1050 i then Nat.sub n (Nat.add 1050 i)
  else Nat.sub n (Nat.mod (Nat.shiftRight table (Nat.mul 12 i)) 4096)
theorem endpoint_eq (t n : Nat) : endpoint t n = endAt t n := by
  funext i
  unfold endpoint endAt
  have e (j : Nat) : Nat.ble j i = decide (j ≤ i) := by
    rw [Bool.eq_iff_iff,Nat.ble_eq,decide_eq_true_eq]
  rw [e,e]
  by_cases h : i < 1050
  · simp only [if_pos h,decide_eq_false (show ¬1470 ≤ i by omega),decide_eq_false (show ¬1050 ≤ i by omega)]
    rfl
  · rw [if_neg h,decide_eq_true (show 1050 ≤ i by omega)]
    by_cases b : i < 1470
    · rw [if_pos b,decide_eq_false (show ¬1470 ≤ i by omega)]
      rfl
    · rw [if_neg b,decide_eq_true (show 1470 ≤ i by omega)]
      rfl

def revPath (a : Nat → Nat) (k : Nat) := (List.range k).reverse.map a
def bitScan (a : Nat → Nat) : Nat → Nat :=
  Nat.rec 0 (fun i r => Nat.lor (Nat.shiftLeft 1 (a i)) r)
def feeScan (a f g : Nat → Nat) : Nat → Nat :=
  Nat.rec 0 (fun i r => Nat.add (feeN (g (a (Nat.succ i))) (f (a i))) r)
theorem revStep (a : Nat → Nat) (k : Nat) :
    revPath a (k+1) = a k :: revPath a k := by simp [revPath,List.range_succ]
theorem bitScan_eq (a : Nat → Nat) (k : Nat) : bitScan a k = bits (revPath a k) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [revStep,bits,← ih]
    rfl
theorem feeScan_eq (a f g : Nat → Nat) (k : Nat) :
    feeScan a f g k = bill f g (revPath a (k+1)) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [revStep,revStep,bill,← revStep,← ih]
    rfl
theorem revLast (a : Nat → Nat) (k : Nat) : (revPath a (k+1)).getLastD 0 = a 0 := by
  simp [revPath,List.range_succ_eq_map]

def scan (start size : Nat) (a f g : Nat → Nat) :=
  bitScan a size == ((1 <<< size)-1) <<< start &&
  Nat.ble (Nat.succ (f (a (size-1)))) (g (a 0)) &&
  feeScan a f g (size-1) == unitD*(size-1)

theorem scanTest (start k : Nat) (hk : 0 < k) (a f g : Nat → Nat)
    (h : scan start k a f g = true) :
    testPath start k f g (revPath a k) = true := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [scan,Bool.and_eq_true,Nat.ble_eq,Nat.add_sub_cancel,feeScan_eq,bitScan_eq] at h
    simp only [testPath,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel]
    refine ⟨⟨?_,?_⟩,h.2⟩
    · simp only [cover,Bool.and_eq_true]
      exact ⟨by simp [revPath],h.1.1⟩
    · rw [revLast,revStep,List.headD_cons]
      exact h.1.2

theorem fastDirect (n width w : Nat) (lo : 8 ≤ n) (hi : n < 6000)
    (test : scan 1 n (extractAt width w) id id = true) : Good n :=
  ordinaryFast n (by omega) (by omega) _ (scanTest _ _ (by omega) _ _ _ test)
theorem fastSeed (n width w : Nat) (lo : 6000 ≤ n) (hi : n < 12720)
    (test : scan 0 (n-1470) (extractAt width w) (endpoint leftTab n) (endpoint rightTab n) = true) : Seed n := by
  rw [endpoint_eq,endpoint_eq] at test
  exact packedSeed n (by omega) (by omega) _ (scanTest _ _ (by omega) _ _ _ test)
end Sun

namespace Sun
def Span (P : Nat → Prop) (lo hi : Nat) : Prop := ∀ n, lo ≤ n → n < hi → P n
theorem atom {P : Nat → Prop} {lo : Nat} (h : P lo) : Span P lo (lo+1) := by
  intro n a b
  rwa [show n = lo by omega]
theorem merge {P : Nat → Prop} {a b c : Nat} (l : Span P a b) (r : Span P b c) : Span P a c := by
  intro n hn hk
  by_cases h : n < b
  · exact l n hn h
  · exact r n (by omega) hk
theorem complete (small : Span Good 8 6000) (large : Span Seed 6000 12720) :
    ∀ n, 7 < n → IndexedGood n := fun n h => toIndexed _ (finite_reduction small large n h)
end Sun
 
open Sun
 set_option maxRecDepth 80000 in
set_option maxHeartbeats 15000000 in
theorem case12719 : Seed 12719 :=
  fastSeed 12719 14 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x887e7e39ee55fa5761e8a92823b27e627b23f792fd55963813710e87075419c83d08bb4a3c07d4fd8cd141557b3a2b67f179f827c0ff4255a7a60f3926c3ca45de00a57c577d4e8541f7a2dd969b10a7e50413fc6541840287580a7e11f1861e211a97d2a7789e482d20448b23f6154271400f45a58dc67c78c733024b642a0117044314a22f9888c865557d54a553e51404a412284ada5bdb4658c0ba14ba12964a8032c021c1b00a1c03e6d582a628b8b4261a19130f35a07817d393657d60f41f48f1487d0332ee13e24f228c0a4c9c4a218a4bd5ee6aa67a91d6664f91a03ec18805d509955fc03399e20b7a2ced6ab88eccee3c70c5d398eb322d4167259d07b6abc9535108d18920e14e55a7607564f5f8785a08087ba055c136e78d9a5c3bd56d0e704f41ef88f4a2f45d9929806b0379 (Nat.shiftLeft 0x5cca5e2a04a232af02e613123746ca04cbacd6a04a959c8496f251859496fa59d8a0a2820b603118c8c214cebe36341612479904640597060809839aa50ff627587663798f96a6e6b3228ca9170543f36d45a651eadf5f841a18811e28dca7f1902a33259e8f41fc67cb253b354d663682e3bb8b3e27192ea4e68dc94b65100bf828898dc685da4b42e111270e8043a59912a2b81453858e812a3e0a8c59381ab62fe21931ad3df12ec144aa968388f29a466751c046c3a19668899b88210ee6ade80960bbc0098471d9905cddca2ae9b7c15ea65e86c8fe840c0ff55eb6ab9a33428934bce1531282dd0f8dfb695b1f6e53501b760355324a026fe7f48c484861636511a410ab4662b8be2220623991b700c1006435a7566654af4ff97b665751307fe280c98611b40018eb492f21654fc5bab 2464)) (Nat.shiftLeft (Nat.lor 0x698c04849e3977dddf35c245a696ba40642c045c07b9ba4950100146f60d2aba800f061a3a420b8c1d3abc3c084d210488aa1c09ed53b048590ce547c33553f07c7522ddc800fd2c63e305964ee1010617208774e5d7533fd62f5a267039a550eb679e61f6b2dc687cca0e09a91ccc2e009ce2b72b7c94123bc0e841aa61218940a6234b01d83006395b917bb402b02ed69c32c89e95348b7868d8feb6a4596b210ce5144991f18409f5e6d29b75ad6d32f54744c716949a424e95a874024ce36c8e393998ede3368b6c9608199a71450513fded6784993221b82e808cc9562911d7c0c1686505302da5c01d3c75a5c6d49d15947c198f75f3d842a41c4953bc58db3cac3bc66fd86787e62bd7c44562954e3f76a694d7714699d45a9220ae3abee90d8ce74ef51349944c576748eb83dc938c2 (Nat.shiftLeft 0x252e32f8cd03c01310ad602800d569358b742533784c2c3165c8514182d4048e74c43f11da82796a6620d68b6ae81dc0a9145233e8f8e50b8aa2257cb8a4aa90d65b501b87341dde56011d46c3298a8181c8286389556b6639b8c862d69dd9f967c69d8a4d613193c1535e4b452f7ae69f7c5b41b1c683a4d013d912b26ec84777bde41125de4a7c2048013f177366a808a957a2705abd99b8c95da776c84ea12f279daa16aab3e80d840cf01a20e803270a4d724261cc0b73fdd058de64286be9b1a8f1966839511db9de9d3b0b342b3471523c48e80ea04d55472ad5b5d52245a312fd05e68a9b26740ceb1119e7199431ece055e7d4a4d882a1ed665c83452bd5b44c65087eb2f34f07b11f50b747361e8d68b20db51094d32a66bd7316ce6a32010c428592bc4ec8dfc39005a00adceae63 2460)) 4924)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x2170a1627c99f5c1a8044583563655e57dae623a5e4e0c842920fa296899a640566251c44398feb4996ce6dbadb6be06ae1a8950d55bd66e5fc5722e0278a2df13716ce4b27fcb1781adf17603c4d7afa4895215c84b23dcf334f5d396a2ce7706b608d52976341adba93aa1f0c740bad2863d30cea8d8258eaeedbcb4e8d3ca2a59bc680994f89dca4b37c712386f660ac31c143e627c78f594e13c76d9cfe4234be18e42bba5309b4f2779b505194d5d8364b2b579181e8e69a76a382624377220a8d1585a45409d621e893624f81de1f2cad426d07aea050528afb2a520f066942191fa998744ed750df99ab15d4ba70c0250298455149e4da5f6254892b94e47db5b9ea358568ab02bae2d1abe610609162ca10d881b905164e099c268ce8f317d4ab3efe8d9847624fa5e02360e2eada8c9 (Nat.shiftLeft 0xc916a813bc99b5b360814f7fa60ce863bc8d223fe9b4e7fa17e46788550ac4a04a9c093ac68d1ac8522a65815444d52a91f76067c4c8160289ca1a02bd101cb2a23b139c464962e440c9681f40f4a5451e29068689d73567510180581a0f40fea4423ec979aa6d9c6e80385ed1055bc957c3624eb596363338cbcb9fa79e2637a3e8f7557c3862924daf3a5d88b33ce41501d05ada4c691795a0dc82af6b258b3900738607a38889538293c9a5090dc2974c933c669271430798fca65a89455b9ab44e2d40639424228d9e21d9b4480e346a41c97f6be19bde473485d59b9652047760ebde319a0b65ad103c75899926639a3f8e1c85b883e1a79e553793e168c1409513f328c105ae822ca16481d6a0edd8b70cd9ea50c9b384490b8e3660c0c31797f861626c29ea8cc8a14aaf110c8317806 2464)) (Nat.shiftLeft (Nat.lor 0xca49f98287339a583f19dda7a8a7085d38bb725a4ba365a2542158621784fd7e28b1950075c9f9a3248f8282d4a292b1104c284cee107d29197ad5f790fe48eb14467df8d615e8470959289282679499ff27bb818d0f403aa631e41b7cbc2c2ae21f495faa8fa107db6f931c8a921307813355e5d81012314c14a434f3d38944f09d912a0b2c2442670746134c98c97e865016ca3aa8f2c369900aa222aa48cb5613990dc4f741ab520e1023881a9182992851a544994a6401ab24989b3121340df58657858e0a3e4086cd013e2c3975b760b18789bcc6cf5a8575e5d5b04668e4919a53a9172b1684516183d08f9464d60c1837454e1555ac520dd8906f89d3a6581a923c10b7e58a04dc0d20dea33c0fd62285ce281e023282c221292d5eb77a402030eb284ca91a7bc9d8a6ec01d5e7b4834 (Nat.shiftLeft 0xa44190db3d2d3bf78ae46772657c28e11faa3ce599865be2e195d61f12b948991fae2216a0d7917b7d70f5e255336848d4210f8126a1720be90bab7eadd2458a0d9b607b49d5e81417582129e6a95c202a00cc16b99aa7dc3fd8fcc90c23da67b03d385b51b1abcc5464d713298ebeafd923a2686388d02366c7d3569534d8b15f297bbe1235745e2f7601c1251714c49758cb032a920996168718f544228ae9b7b533c9e428e16a492c2a2c82e9e8c42b15e066592b264628269e1a27ca389d159d50bde3cf817f7a9a3ae30508c681faa248fca3f68f95962421ab669a8011e2ba919e4b00ba021d990e60023e0107a1243eb0f443b7137613e844029b67c44f01f9e85315cb596d9dc8d9859d04a8d0627810ab0eedd11786e97d61554c7582d8b53d7515124398b048be4a9ab8800c90b25 2460)) 4924)) 9844)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0xb4b8dc6f38dcbfd8b54d1812c835a6c8db686dc1aadab863523dd81887dea2ec43c975a71cd6eb57ed84458f98a5876679c912a1de8b24f539c747a124ee78300b69ed58a51e56a05c573430fa648c11c84d9597168759c14f75590a6b03ad011a1e8229aa78a88aa03a13a47183797b40ac42145cc2b629ded8a839ba8609b61f925ec9e9d8e5158855592da3291a026721efa60c9ec26f00ffe2e71375573cfb9395d41b546a23430aa0e863ea1429df85b407b441c11ce9f37f55597710177296e236b0ece6ae9db27d0aedc9d867e82b51262881a472a104f9e1db6d8dd2f743552515269ad7a067be5b9962d5a6ce6734fcca531f4d8239f8d963aa561544f58727262412a4983235fdc802a4468f5a12574b10cd76b065a56106f9479545599d5c9da6b4ac522d494920c37b19c65f6504 (Nat.shiftLeft 0x4e4948c098004193aa4fc46182af4dfa20386b99d87e21e2688e9ea7660d32788e09337b6e3d715e4131704ccb66b4a5c809aea6059e1a9678f4b5f699daef89edcb45bf90b4356a3803dcc83e44092f0788ddcf21808ea950cc4741ad6212a347b82a62aaf0f2cdab4a5e81d9e94421014659b9505ba077c8116060a60680e439a6e0dfc76376a795a1d5c15d799e43739b7611594642bc6bdd0999eac250d2d66dc9bba02068449e6510d12e4bb55ffa6288e8142c700925c08c0df76f26506846e08829b8a1e26e88a79ab022610a1be37f3141c3c34ba93d153b98e2e1e7017d72d5d5d42b69dd7320345cba06eea4c85a64258d316324f69d59943592884054957a242239f556db651caab1edcdc52f10e56208154654920fe9145cf3403d8a3874222d8e14b4dacf999c02a032a897cde 2464)) (Nat.shiftLeft (Nat.lor 0x43a2feaf0057015c6b8780d5617541d4024f45aed94643c502f0212023a7007f6a0c049e52b321ad99e6af58b796d02a59d4091994524eeae497290d9954d87157ed7d19fa37c411785a3992e5fb2a66a76aa489bd963473f19597bae5566fb903e49916c666120ca7079fce56a959e6505f576b6e2ef54e54346b123d99dd43a80b8c2e77dd1fa6851196485063a586e65cd75bd29b424cd4045ce5636689e47ae7dd55a67809591804da91a012d97d44660224532abea8f6aecaa398096ae88d29152117d40b033c4e3147e13686520638a15c9d035a5bf6c956a269483fb973a17e7591ed07a0a439958193c91ca5f35f5de672d6db8b266c239ac100ff09dc09006fcc4d34928fe7ba9d147915243686559623d18025901b861e507d64d0dcdc95e17a86ea5bdc2c2d869619187e652685a (Nat.shiftLeft 0xc49e52c754056cb8e07a30db5b6f605ac0112ab7451d09f53a546d65f01f29a8aaec0b484f200843c431823fa012166a6bcd6a56c7445a623214e707247e748000e7a723e911144412fd89942c8ca9f76bd9ff4390ac6a1b256586441392b912826c25e37437e78c0398b22373079028824bf37608014534bcb38b5a872a215ea50515ac05a9e217d8dcf0a4a19206004c0e2c90ea57bede774035b8e697678080cab9e793081845c95981e31dce54314f2514566d844e06fa1fe2b8866e383479d412ae0826ea2481ae87a6807120cdff845e46d0d91e5b799659aa5aa502ae9a192a696b5a96a96d272a5b5505443d90aa02aeaceab10ae7567f464d7fb8fbe1bb7bf1ec47829dd06d68f223600e1a4da93c746dc1f35438a792f60f123bf1cc24ad22668359bce70f14886de1bd66b8a0f81 2460)) 4924)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x8ebc55a26b90d76af9a1bcbdd4245e50781997f7279dfc65b9144a0203d462a9ee043b8ab22b28e0e038c114a9242ff2b0c8f33a74c89813608b38ca1b87f41323a63cfb1267c9393454ce3551008b942639da36d4ef234d8ffae8689f153db3965f498875c13ad47457256846544ab7e4c18df0d92379ce0442f563b50804e4130850881ea3eaade6a8b15290a836e125853dc7f522507db912e79b07227efa85cad330ed8f2a92aa386f810003978e2e3c64ea336648a42538b7d0411daea408b0c24c171ca0aa441839206611babb445f9f2884ee1530d345074bcc168a7f9d4c5ac173a5c04fdc54bc41a2f8143093469453b114172bb62a9814e00d5e6dd0b8dc6ad5af05dba7731f40042e73fa33da5f86de59548659a57a858852ac517c457d44f88f13a04e44a0d407e5dc5e4cb2595 (Nat.shiftLeft 0xdc423c09ea461436c0ae675f5f9d9764f5881540a454d1462a8276b2944ad58504044d4a952f180ca5f281e95d23a69cac46fa84e0e58322038581a69e9d5e6f94bd15eb5be602da0968797ad279009a80377d600c8070c2f908725d8907a0007d5503d5d1561d404a816a39a96270418e052b5895457479f1f9cdf23b8170d64850a44a9570a0f59ae658395d289d25e47cf99c34a9c78323847ec82fe12f5accdef448d449753c2fba23d79423e08c02674b29867d7050f49060a5eabd49822b36a48d6697fd60fa69683e448712018ada3349298f562498890085a9f096b02e005e94854c760f1a9c2967a20da8c10348aa5bc08cd46d5c8a7b9165d4cc6973a6e67fd20bd98d416426c3af4d952eac84e61296be6ecd84d14f4ecd3d0c7ff3808dbd24ae81b4b1ca2527dc8e02750dae367 2460)) (Nat.shiftLeft (Nat.lor 0x1b3cd8f379cee6963968dd51f455a39c06957416eb13add97c6506967d2d8c1a6a5582718a2a08585f0b5324dcd3315deb8d6f0d4fb1fc1d9815800fa893978c69c98ec7fe9bf85a2049a68f0eb63c06982787c7a945f6172a9561bd99c64f040c9b076b466cd6ad4a4d27ecfcb900a5c949f584565341f507dc373662e3578e660930b6c14b7e7d6e7ae948695281cc0545d9739bb492445827ec10b056eac6eb91325d827785de53823e9b3678d9566e9916c4e993eb69b1dbc56893fa518d36b3b4ccc4235084f3936b65aa7d4434b6c1cca0544c5384592b524c8e53564caf27ce55f91a68879c9654d5fc54f465509212f7c0630a883997724e933c44fa20926b0fad7d1ab7f5834a3131f7e48b17369d982e924b171e0d1dcd410ee260336107040a1e983848de061e97db2d38ca277ad (Nat.shiftLeft 0x9204e14f7ffd8293f3a644a5b814575d815c08b692448225fa0789eb68540ba22ce89c8969a6214bed9313b550a9aca2a65aba6a7a770d43b796651314e5e5f8f0de9165e10a2121a8ce0914f6a438225080f85429df62f50cc814fae912ed4954a092f68829211a9ce6f1e83f95661f3790d58a5940a0281a09b26b00aa031a0ce677e191272895794a352f12eb51b9277177454d8f934270e203be04700bb225c92c91e851c89e6861a26459711fe2338a1028d0a3659ba52c9bb82bf7e012593df4f2363edca39c1df837c853fd5c1a88e2fc0b8d2fa57d31fddcb514b09ac2a28d1c22d081e20419ae0f80476164c583467d89842201c551d51390bd44b7888e7e72da89b15dddddf5441fd43df9ab95ccd59c4f8e8bb2e049c5542d71b563c7b9af6e3fca61de544ed09c45cf8970797a5 2460)) 4920)) 9844)) 19688)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x3da5b856e84985295ccba2e110164e5ea8fab4cb056c3568516c4585014a4867149cca7515e088041c11027c10a8c320036285bdd21d50d361c585361b166603e6b90aeae72d2f702063e1ca904b6001873b52d54a7e2588e5977849c59eb6e361e56f86aefab6c7b33f1144b54fe9f70869fd140bdb5304342690fdc31507b02bc4c3e91209a01cf8a819e84f65c254724215673595383ee947390cc5509102ada07286e8219ce4789e10f99069e3a80574d5386b46935089c3fe4e23903e08c7f221827398ccb3a7d90b554e9607e522af6e9d6919294fd3367d0e788324e425e0f988949e2a6469abc6ed1bb66b7604f5285503517e26f807d4233b0447a291cb9d53d442994c236e482892e0cf6a5a46c130c49f27dea4f67c70cbe8ddaf2e37f7eadef25b717800c6c237097a8d4a1d50b (Nat.shiftLeft 0xa64f3d3cec01f92ed06394ce52b884dbb725fda73948c0c38800e693170496927a5ee6b28ba7640d9b32e5dce8abf1b2c5a694ae52a15189ae9edd9f4e52983fcc6f9c4d1ef242249291892680a0a66f98b951c5ba11a29f3989270f88348c52bf0163990c589d4c530c67438e9e33e741e21b79853bb5c0d2e510828781f60e922d9abeb51e1850417524571c59726384e777c5840c13fa3bf939e46326b881b22debef7c8de798e21f0a25ea6847ae6633877681357bd1174af947379555b9494da9f22bca7b25e5a20a4a9d9c3090aa84024bc51e4a67f861d9a837c1a1c5e0e2b97ab57c360f42564e962ee0eb9d442c05388344147462798e3737e1be7d6daf06ca99ba24142920a0e57a7f0d35f77999232be8d9a2049c900d2e9e4aed4b5d2a99739588a3b8a81d7370501c9f7edddb3 2460)) (Nat.shiftLeft (Nat.lor 0x913636a198818148a661f31738ab3c46516e59944cd19a94874a7f300285b9bbc8df2cbd8437c3892238e1b5e02fc553263c9b9041a5897429413537d48e15a90836139d38148241a27c895a128827612d854c057ea426521482406d42769c435289a4558039435e0f695416475c013a30821362df89a97450103757195c2cf63459d59f319e9b6805647d39ca4e82c08b5e323a9c19afe3e3731e33f7fde25184dc029158c4a609925e0144053813a28a6a6892484a311d521f48790a7dce07cce35b3e21a2e5ec14be6445955733588912745890bb894232d1d6a812645593fda149ce98aca63292d5e29b11480dccba00565523309e395be0d598e6acba96dcd2ae627a926349319bee7c3aca5ebd7225c7d10bc42e08f811a5d112d94bfd3ab486d5215f75306469918c6cf1dee74110264 (Nat.shiftLeft 0xa32816844630bd838ea664031a951f6992769774c46a2d8c459425c39a4f5d425ba95603e136a80c44f1653d74a5cdb64e6a33013e29d4204191008018c8fd25a2a71916645b9ec01f98d4853a0eea30997a23a51711a1744813f9230882093a84e9cc379e59d8847a563a4c24d453765897464492f1eec7fc4ca93304f524d296fa6eb91da52a60b4fd9299ca856a9d2ef248d1cf9bcc137925615990d581495264fb97aea448e7a5f89365f45300c8732bc249090585b29ee00078a222169d1248c7ac0d0442f8d5404621f0098aa7409e4346028ddd14addb29a0b6819a19da1e23e6b43a6f2b600ac824b57b500c27daa8011c443f4fa5d5ca2002844c6a82c81860837085f3c5afcd264f1a56453cd7696ed57fd34154bd2dc491b22588394dfcbd65099576983a5b977f424e9f869fd48 2460)) 4920)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x9765eb9d36aef9e14602545d6985a456464d1652d1f5a928e139714e54b79fc9ca2640ae902740571165a38a28533f5d25baa755db6b2dd8b005ab95342ea268a3908b0862452105bd927a881016c20a0f2e73d1bb977195028175061067a3c1357080c44b50f543a928a33d2572a135c5a6ff210e09ee8fd0295ea54ce66456f083a9586a50886420f57ac486d2b14b7334245156819a246d51ad36fedbd1a8ea7b050a8b0935d4eb33c6cdd7134e6e42768a3d26607e31f856ef42cd261289d477264ca112bd4bc03f9a00e440119c40b8f8f36ed0f72f30913828e3898a3e0e12f6cbe830cd07f413d318372cc6d28e49524ced9d7536d3af47fca8b778438f30bcb9435f1a9c9eb0172868d993333ea43903496426092902f228b08ab22948a44220abb652162342a307a81db09d4171922 (Nat.shiftLeft 0xd17dbd61269719e686d222689b14c03ca9811734dfdf0e9c8982638a5226f09c005a45a8669a6a8a32a248058078a205236485d9d265fd1b903100c693214aad25bd7b54d656c453b1e0765f9c648cc00db98bc597a02809416a8cb889d61f4048596c72326ca94724f9a5567ed303da2726187b224e1bda8c3ce4e9c58152072813287d5ce972b10f45c5168c39d8a75691d8d726ccd432cf8c52a1e9a507ac9068607272a71190843c98e2124d4f743690a6a25b82195a05b93380cf6f44110ba541ab4e63518cb752598f4d450cc52dc3330bfa6d796864ab071c3f05ea4c3c393288284a67c5abd858c7c31db414da0a2747a1ec0986b1d3f16b71aa4d2d72afddd701e8c93a48518764ec3be143616797e6a870a7ab8b9ad0aaca3a27f857d557762ccf593fcd0484110f9a2994c392a70 2460)) (Nat.shiftLeft (Nat.lor 0xd65d64e1acb5c917581db87cc175253715454fc04015e18d365af239260980220a3c38a8f89647a6504d2556183eac892a4a8028a2aa2894c915dee5a524133275c7af098c1a58b94a016d3492947ce14a7c667adad8eb6c8bb5b6956e00eb85441580f4411c6b5d4bb16ec209a44eb2301b00238a95a28255c9074194d8a3ef83e8a56eac70c18112a34260c14c052f219c96c2d69fd802d97138c5a0b47ebd4b345fdb57482e47b8c25ec559661552c469b855c197a469224485992d3478d32c9468ae61595cf95654b19298e60b0b91ff4a93a9e86e71b6d8d0e22f910ea27967d9cf364e797a8b93c9348cd9d81d274fa34a8dea8382e26f9961f9e9e7928c7a3547ea108a4f8112271d165499ea6506104ca7263209c876ab809fa044e8bf15c423707bd562d2356cb617702caa519fde5 (Nat.shiftLeft 0xad78f47129c47b82461d50cb846b9f669dd85c4fd53f34f9941c8f7c3081fd9822a2335cf441da9beaad718441516a6ab50d8e15d8dbe831aad821815d5af9823641195aa27a9b6a6648d6661589b53e84d523506b780fd20c4967a620b92000a6165e6169e059211e71f926554f4c5a058e1ad7b2c9972708bae4ef96b634c8d9104311f94809925436533d3d2536f2d12b4297f1a640fbcfee477249603504abaf16a3fa8bea53a9c639c4551c9a721c5679b7e0c37c1c89149ccfe147d5c1d13e2b850e42aae91c13ba896a97664727e405f613832a0b9e29163cd56c493f8a8cd31305c45e0b295e25a10ed43b28d81394d7687e4e2f98d7227f9dde5c7a45635d70dd7de631111067093144d2d5671e893504d28d0055c839e13828c99640302af483a6a158c7c4d21fea98f80ad484d49 2460)) 4920)) 9840)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x760be26188fc4fd94d200c011d98013320a56fe577b65e4a0525749d52d04f7036d07e430ba30a818847c0b199889d720a8a6f4d69355dd1000000b301e5af57421db90611cae5cb18546ce83e5a1f9bb25799e0572bd41e558453a6b7ced7402d76a39710c9432d07b94e624d9d566de6ef1c20046c32123be6e5ac34f7185ac37793e11d22c60833a972a12a77821e078526678cdde377d91803ff5e85a6a51bc3e5e3c76cad52a9a38d4c47c8acc2dc1342428d84ba68e8ae99f625993324ca9c1aae43bd97235ced77082e1d5874a8d0d3240ca0a9a6abda7aea283a60ddd02a4378a13d0b224493009932b2b6291879a3b5fb08a924f650a4efe35d8f8993204943562bc706b658c98c27c69a22629995c7b04378ea00a507a796eeb4f03300d20e21aaf99024fe083aa239dac1f601a2ae (Nat.shiftLeft 0x920d0794462312672960406e6be4a2e294e056c4f73b8cc5345215bc78d953a5a60bfe3fc8a604c49e6447b174c7cfddcb7d053a22274acb297cbef3300e965caa74a7099a7e0774ccc5c9aaac14a43f809412814780b884da222e1f109f566c4eef3d547f269396025b35b646a5d8fd612435f0270f9d2f0d34f2d44d034924add04c09a15571ef55b06a5802203447fc0f482389c388761f9c89fa3f19a6d563526c02a2bf4aa91fd0350aa266926b4295c8f857a59e84d557b368189e1270a6d226c949fd519984d734434aab006f055275850fd55c5ac664b146a4bb93c20c3a93ea4398f35ebd75f4bad25779be99b6ebc7c32904fff4225695994eb8927bd6c55bfd9ab8cf61e179b5a956a216a064553b330293623de4f3a3e456f498d8ec04628f9e78c500e063e8af0a6845d989e71 2464)) (Nat.shiftLeft (Nat.lor 0xa463ff602e51fa2c9c1a79a04352becae84ea8c020e1c19ba76e94fa4e01ff9c2437f95baac1aeb52e44b05c6c9b58e6b34eccdc3061eba4b4206d7705965504650b0b4459a842c52410480f24c80f10396122109ca07278f8b32633e9a78a4a2867ef5e6952d56093e70e3a58e1d227cc67dd93d4bf93729322032a1ed81e577a13c692c01fe8d18c699ce5ef183171d5ef90e880ce76a67679ba670d95dc2f80044594093026f410293086844e5112544d0a39307a98d0568a665a44c087e02ed07d730fda8b33d8e26281a14b665ebb8a01a41f2abd4c65ac93a94ed43826615f3d7882b5574f5ca51f34d857688e8443223ee8d8a0768d0044a1fcda4d7a6656d06628370e008362ea8a1b361917a45da4d639291ceaae9d4a5e683b00d31824471164252a9a377a4c0b7109db210886a3b (Nat.shiftLeft 0xc2828a0ae6b18fce8df4c4d14baa863cb634d07192b615f6aad8a7301582c5bb8fb6614986d91d4f063ed585721c10245478e103ce0f5125d68bdab32a506f222eb6ab9b660b10265acd2a62076940f39ede6b75fe40915f452650a04bd081e61aa90102060ea92e079ce8aa50ab4046a27c8aafea3e5c3172f5d55c936a648ba233c9c78c0ccbf6fb1a847151dc5783621a67c1836ab1aa9ca48a86691654c391792701fa58ae67b44487eea6e05821b8aa750cae4c58a8e910041115ed95ba4de67b15d03e20b54393968dd93285d86f7630dba22c2958a21247867f19ef775a30401866bd6e548ff7b4571d54f0b4c2208c8a23a1390914a7389bea0568088e8969f549938f5f505f7180e3f0a6e29c729e070022e06acdf3aa522ba264526bc9d62946a2628109a729f80b4eaf5935e9d29 2460)) 4924)) (Nat.shiftLeft (Nat.lor (Nat.lor 0xa5c2a03e7f99db558ea5fa9098ddc58b360ca8f38b17845859386985012090857f57fb5991921dea30170295029dddc436926f805e97f873e3a366bdb477c7c1492474d7e35d08ac254133a4ac05aeacc668595f59613b3c48502f8dc98815643669e9c9980e5735f2e76a857a3c093252fc03a204c5c089fe2725ca79b9a9853878ad62748a0e3919afe096814703885b616ae30184ae2d49a012443c20e0b55ed8af67e5f265459aac7201ca164dde6c42313362a1ca5b08750734760cad2f9c86131d8a0065d21930c2d53b472e3051f65387308cdf47b5249c8c8a8ea0ca456daf2436164248b31fe481da4a63658a26b9b323485c0b317ba5edcbff4f7085483c025985585453e84e1b6bac06416201568af22932944a3b1e4c91424c8ea239e983f5b5cff4887922e97165e3a0cd569a0 (Nat.shiftLeft 0x41d2a78bbc6e8a19c71f187b42a929a57003d86064afeac7d06712bc1cd2b349412efc25481f56a9a2b295a8d3c3c22a08ce21f0a27206518ba806a5f1986eab39fec89e87121a823f9d2c5c59efe91b908e23791216b727b66fd08225521301505563d83d83426e21e8755ac58f37d47f1071033600bd7c501401cb8ba5c4d6654cf732eca592810bd085bd7bf3ea6a4d0159fcb8160176a60233109342a111f40c7242cda527449742288fa8a0ea4c27d81a8d8f9c3964c7d18108462824f95ab068c9a1a51c12cc589a29c83400ab0fc90e19d1eaa37efd06f32d49c14ede31fa53290085896b88082782aa9c50f523d1a72d2cd872c0da7b7f9665d4b7a52067018b28a6d1d76e0954b46ee07700284040c8a0559ade4a79f822c32e6d2a94b7d57e7e3250a1359e8079725558f7158410d 2460)) (Nat.shiftLeft (Nat.lor 0xa88b0a3490ce18b49ebebc3aee6a1c161c88156d961c74593f240687cea2ea18a82820c6ae12b3cab5a3d405bd4b25a01f4299de748a06818568f9a685ae5e9763b840386dabac09fea0809e8242a39e8a316dc1d261f440a27322145292241024c2fa0e44eb7aea4026321d05705ed12f616e0a7940ca6b597d4593c94d496cee8e3a6be84397859c505197c00b14082a0faa0a903202481060976fc5c1892d2ab231b0d6666d036e0ff853b99d280e7cae87773d904904a453112801e94e095e35bf564f7cdcd6a34789e23d80ec548f53f93cc103a450e4277aae52d930d02d3f24fed277d2333cfe6af502966048d937a52e58167fb29aa03d401580d093c2521591137452513ee9255035bc12594fbd02e53db2e2d38dad14cb99ef62b5a3ce920a25a2a1a52a9f908e8371924df158165 (Nat.shiftLeft 0xb8ce5da872e1a2d4dcc30f110933844288b637a0eba20c02c88052a1614d2668765d8614e7a64e6930ee93e10abe298a2b08c0a3baa882090790801313029a6ac7abce7861da06f79906106d39b4b1132634b0cfe07661f8556964122e1e40a7baa0244802ac060187c1e71c707f029d98b1036566de46166304d8558158394965d311a853c7120ec6269e81f10ad64b6815ab169b648491f18f641dd293a3fc0de005caf22c68a921fa8849a915d5d7dc574763c2a9aab2696d997ea2102628b5a34ea41aaf93de7110868911a4a847ae197793d0bf890e32a4cae4895d8e1fd88948e9200d22760ad7dfacc02cf12792265090dbc3a9def750897425261fde936192a99f22469dba7410668c772a52b48455963c5544de588069271002733527d6574aad09916f4e5d2da4e5b6e8c48b08be5 2460)) 4920)) 9844)) 19684)) 39372)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0xb6456ea0f0bc590711d44f3016446d5a34f2129a25cf76f97d1934dc2d7364e1d4525f1b801d80307e2be716920113529da43fa50b545a577557f04307da21fa7eccdc3647a3be062a12e85b0f6e39b1a8a72718341136b5901352d408ede8e6859f54859031050f134568a5c2f758deb3ab8d7ab5df99c78121fb442997604700de275e0452a31028b16342475add76d0d641fd0455eaf71717286c40ab62fec96128b57e32fd1cb956fdb058ead223699a5248add5b020d48fb961de488c821106898f642b20c42aa20c8233b01f1ad5153753c531533188d28ed240a8259fca84163b14a7aa116196afba8ad9db02f4f669985c05a75cdb9429ca694cf9c144a3831393d19243c3266c085cee44610a4c3e00915352dcb3722030aa710e8e8171aea659cdb76eb9af62c1a2e477a0b3d31d63 (Nat.shiftLeft 0x87ec9ca462194f07606b470ff052d0eac2cb2f90bac6040c4e73d4535146627885e67db710db7104f2bbf93ae8b469298a278d29b0a42e3758d1ce166dd1c8e00d1c7a5c223763d69b2221dc8da3eea0dc419aad06a7574f7c25d956a4d58c9d5a9049529f82a7b050a3e9509043890dc66b1cda1338e0151b0a7633a647490a642d6a9542d6795de77521d909922add9f452bf383cedb2f54ac794de98d9489f52102def676183a3160a1f67f91a9e4139eb880a015a99e0d730e342de4ba51457d85e1c90023ce4f553fb0409f75292d9f7a8d40cd3e404b4571aad44bb096641d16c856995508b650456ec5ada6910d292ddd699735e2bf8f4c9fc4d10d606d01284645d5bb7e9031108a61e6a3b922a67e1aa45d2263ca27a4c6964eb770fd25c083f0dd612b272c9d01f0455796ea3251c 2464)) (Nat.shiftLeft (Nat.lor 0x53052ac2be0fd227c58840d61c7b8e5e3cf245ea470316b7d12a59f45fd94d122d5c5da81638d290a66024467cba2fe96b70655ec597a393af591ae4fb0f2843f88e6874a5c628ea99f2e0c0ae0c129bf6fadb9f812e0cc844544573c6b4c680d9fd67840aa14593466b92b3d0708f032eccbeb26dd1aa3c2a7107f81e1e40a90a061599348692342926237856253cd470d5e78d8638fabfea4f16c00f841a4fe596c5d7d6c9d3ef12b84ec95fa9e559bda579136885917635599cca9b4654fca6769c96783d47f3fdd021301e903374ccde3b327a45cf1651acfd5d06269f4886a98e629c905a417e0af826cd8f2cdcaa79a065f70442a579a9625b965c29d0cc418900d82410072b058bc633796f58df38220aa54297da6c0228c89012b63f421ca70d079e869925630e0c493a0d1384919c7 (Nat.shiftLeft 0xe0c00b9b3929c7c343ed0975bb80214b348201ed5a3a62de7a21578844a42b90fd0e3757dd5a29d1d9a73188bc44791f6577517b4250c6e63aa29a84d69e1793655b1325a15607579562298bb64bdf9574b881c9ac96bd598967eae7186a42d9bac4e05e58252896a261126c4c912c92c3508f3bd49f92314acf28ccaf72d9d3ee4f4944c49792424fb5c41659aa6408d18087fd91323fc15930830174060cbfa833a01600144091619bd4694d8cd6f3c027a23596a6b3dbc470e5cc877c54a6465cfaf5c7d98750e91147358e1c5c499f616281ce3aad43f5e1d54311dd4fd4214901a6d5ded98d628d69b9e1590cddbb7791f867131f7f7b5c4195879b1544cd1a36b1e9cf529586e8dfa68c13d0fa45ef8301148c0a0999c559007824812c407716d699103014c94975471a5c29683064ded 2460)) 4924)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x8a811aaaab206165cfd4ad4c7e30407da222938034224a242966ad6f960f78ea50f890aa15a089266b607dae84f996cc8ce04d4503932e4fd0b1e20f0b991efca3c50213c49599fbc7c91beaad0630d847e0b387802c0aad0ad24de0da154a0d6e6629aec751a31d826662d00e434398a814e5d91ec377b1b304258842611a7ff9aae29f68bce334bd8402a118c9e30e8958281d0462c6e4cf983624b86345a708122ab57e49fd2cc52c36dfebb3aaec20b04940c995fd14f16bcf582c28f78459253691a9eec8de9ec67afa5a939929e28ec22028a7a0c25c11718344ca975e9c97d3184af331ec7d52b059b56fa66d2a1aa6423aa08720c7a08e4869bf241a886c2ec1ef192217999fce7fa9e9a5ec9fda9e67b898c6109805d916e74d70b10e661761cc35394167b659307c75da389cdd0fa (Nat.shiftLeft 0x984f217c128a542aa09d4981b72ddbef59616c74d5cabb2169b6eaca8c28216051776adafb70c59c45b59781ab0851e57254bf7d2e47f00b9e577b266fda7fea8c0049f6677d1c24774a778a12a7eb112c7ed86a6af48fa2aa230d0c5605c15db569ca71aa107e279e28629d822907e06bbd104de3270b823c46c8da872ca01c2b41ef088a4cdd450940077a9f70987905250618c54be52cf960ddd366b545590060056d04edd10c4b87816ca3247f6218ab2a73c157a26e8520b144d911eaa7be9971e18eb24b49f4a0ec80b8470429b11e44050a6456f9f353690ee055b4b2d1df2dac0836c19e2c08a82271448054097ebc88c640af3a2ce3b25dd49100a23b98c5d04713bc5134728aaa93022d8840024f10e44f50309f53748ddc7686e5b29711d24634594b06541fe00c8ff849ad5c898 2460)) (Nat.shiftLeft (Nat.lor 0x995a58635e6b540fc0dac381900d4681f008162550c1f7c9ddb57df5ea972367a38399fe99610f16209883a4944eff4a4856c105124a44d8d4f43ec06e071838c8dee48b927e2ea6920cce283d23711ca4f72094b892fb4c2556b57c1604d88f5210e7841f8f922a68e75435cb652434885222c789630c4f08cb27468790d9c0d05e1a974235a9c2e23138908ee24a1ae70e6c0dc01c96031385e1d5755bca5b820646d2ddd477f98cc30214444530f279a0eb1a7b3090401bc06a3145a1f6ef69050da41780ae919496c220e878db186579df0954a58a430900523047aa9ea1c22572963349b40d987a999a7035d12a1ca5e79a2e821a108aa12b7a1266c2a19a766dbf7021009b52b124c457ab279a3e3d698428239dd27f55e867e6016c0700f700e44350960210488d29f0f862ab8e3c5b7 (Nat.shiftLeft 0x9a5279d946ff55e14e3dbdf8eb41346cfdd53a8c5c0e79c1a3d28d435b80a436a7fe685f5b0d7c7adbd6d968d4f6162ad5139706834096d0ae0d14296152e9340a06b08121033b34c0fae12a82b477e427e6c6d28386fdfb5083c543048a44e0b2459c1568d2a3700dee33e102c40099bd7195fcf618d87f297130e44580c669e64e595e42b8ab0eb02622111c6c49a9870d9be43bea97b992ce813eb4b39af96b6874858a61eb081f40220d40aec7ca680171a7609d893dd6a7c0fe9ffc6aa55559fa4adf2c49e3894c6546a590e2a7a81171105a43ea55034f7a7da213620fe04c712ce2510de49871f5188dc1975e3e0b9401a2b18c5652813429b26be27247646bbc44b1e2e7f10e6051210589cca1c288f49894ab53407ddddfb393d2ca54255738b46a3024243ec0fadfa776856d580f6 2460)) 4920)) 9844)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0x9402b5cb5cabc165a83119beabe04b813ba3db88c1ce3733d37c82f618358c5c5e88fa262881e90f967658b97fd1af574cfcf3bddb73ac5c07c070621ca6829c85b88f5b499d1f77181ca67675d712f1ce0538a0e625d6479d32ce8ebaf6437492e64dd601db179c6a5103584c444d492954d98c043fb0f7aa0ba8908b6a90c8db096327c09463324ccda5c556d96ae51701ade6354ad10745ae6dd831532d57b8dda3510eb02669bf66208b6827d097e3271ae560e5d6e807a43c96058e8662657c1130fda23615da0dbcc226a0a3acaf1a25ea2697c96280e19955de095d6d0b73595927466c78b75de0a178fe9598c9e363913d2dd2fcd4034e5643d9c84b95882d9525421751a64da2395a57652375f35a1450953985c2758fce17426e5509e8270c81121a2373dd8d5d0d8bd7a502df0918 (Nat.shiftLeft 0xaa85b954a9800b903bece22271a34ea6b9af4944809230498c2978a6bb2e3ca547d89eae5dbcf5c49d52b94df4b796cde4059a7ddd545052ba7019aee6cbd5c55235385090019d0404328458437cab9830c9dc4787986448daeaa00b6680e097afdd6b62a61a586c5f9d44a62ad56a68058cc9168357882c26987c99d925d4a368d7b0c4aa060bdd3ff2acc8cb3ab13334105c1b9b8e9bba72d61ba2564947bd088e656a2f6a00a1c68b407ee911e2f7894e817a3090bc53994d9536175d46663bd9e455f3028589b34ad94363bced14e91372958a8f09414bba6f5d1bf25164f159b244206e843a0b71a5903ec228342a0897494807840d50f98de49aa855fdb9e2d5cc5b39247aa568f199d5b8c7b69e83af7eb679b0d5b30e2643126be7793d1a66e39d28aaa12291f570e02b8819f5c50e0 2464)) (Nat.shiftLeft (Nat.lor 0x20b043ea8fad6931fd9d7e79ba2493afdee186756f57775ee68ea23c9129692b01a5ae111fd5a1655d86b47f2450a2c68c6a9ed09d23d60019809a7c63d161441716a884315d9221d91f6e1e89b9eac9ed069c14274b5e1990bc79745e55648dc13b65551165ac44d56a21a2568a12730ab4a6f8a42a5a08e452cd446d04b515d71550cdfcd8da68bc103d847977c05a0790086ad2aac8aa6c1a443ccd172c9cd2d5f28bec53895f037e10805269746702cd7f792dd54677d8e9521d4f934b94093f7cfe354b1d9e55397889a412e0783993634e95c26560d344188df64354bcd4ae21220e941620535c6639490fa32849bd56661b500684cd90762c88b8a006915254c87c830809e2aee88b226a51ed07c3bc0b1629624048518a2628a87826e3e9184539d09957649998295d6ab12596ac51c (Nat.shiftLeft 0x7c0e511064c49b10dccd796be5ada38420d0dd8a1904bc10963b5fb99196a1d84842fd00b2a2532a663a0ed048c0ec68040e7240b9d4e6ffa82e8d5a2e684b606132120ade040c522b4a0c84749c99a426d71bbb672dc476a3d79757fe09495681f054892323204ced2a24b552e440993e045959ee955252ea19e66d96ec57784448150b364789cde70a1b3231e2bd52534a612cc10bb83ba62c71b8408080a90d77a496b6b0db0b14cc4c115c9ff1839e6639514e6d252564d5ad5fbb2bace554ca17ce2fb8cac84f5a8e03be70ea8d2a90116c159167c31c07015be1e6d1e609d1ace4a2cc13336dcc125889922e587ba3b68aef35e8a2438d11d65f5121e49511b82d5887ba850bce2601e9e7aa9f2068059fe4071036379a605afb44476959771a734ed96515fa17e6e7b1a47437587ddf2 2460)) 4924)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x36437014fc22216eaafe8b054cd2d0ce2b389c398356cc1165b57bb5894c2d6bc6532705cedf9e4e25d118822c07988ed2ff17cc99a668799f9076a4220983d0008c0475c7972a209f7d0e18c84fab94acb1f39376de5187581270cf855615928248bca98ea11643b81b1e7499c803a9fa80497ce02be34e0d21330c7d293703190a462df72b6b210c5ab8603d828813acad98a56bb1252c4930db412eaf4e5b5a185db7780412c12d69756eb543978b620984b49e89bc94626db11984c79ae93b226627a114fe2938e142cf12767b9dd8f3d5d99f354663d8008f3102c1b0f115c48f0cd2b5da3f275e9b5157faa5eb3372fe52f895e2e659d5c4284a1c555ff24e090392412480eed3eccf54a3d0f0e59eabda5c88a843c822a67eba0b720fccef4aed9f3796a1735f349b53c5cf9b050c24a (Nat.shiftLeft 0x9e6a67d100eea5c944108ba3489e7832b76fdde04dd232615f02f007452a256055826f6da107b4e7d203b1c72690e1278f6114a4a224e239f1ae037c5e0c103853e00ee6543b261a05eb1d3e5565fee9b66b7344253034f9147e62b52253f05d1f751e76f0d9d9a35379637040ea1a6f41c9b83a5efd5d06254063ab0e27b90507b8ddff0e5013e0a5d2394850b2d30a47e54374889945636d8cac181adec200a99cec330f91de2f48b38047e72e810dd873e548510a342b0aaf23f069a8f241e10001aa748562bdaad88da2854ace0073028ab3b01e003044c488f114c43c0a9c2869312a1890e26f06d881a3a50dec70fba2278c8e296a3219263220a788f9910f1e1523e532238e32f6019591413b025c024128d04338fe351819607c519a1ef83e480d21796245be0e3650dcd4da77c3f61 2460)) (Nat.shiftLeft (Nat.lor 0xe6469846bc20d26b643b60a2b6e6dc2a6fc182a228090c977a10786150a179cc3c78fd4dad70ed4ed92443030df83530eda48234a0f8a3db109e6af9aa60c6a0718fe12006b5890fa3e6a8e02929d15a3d4a3532934e48d22ae8b9e91ea6e84dfa97ea3d01940b407bc4be9cc41fc804d03840510ec4a50e487f70b33442c8be9d85f8f9285fa0a7daaeb12248fd21551ad3aecbc93b9cd19346c99680b087f296820144de3c58f118706c11b195e7a4b8a5b29be573887c7639bbe51ba23670d61c933d4dc7469560d9826147ae5d6073cf11fb3c3c991337cbe32fc504d03544baad72aa802d6b9572f5c837f9e3a17d7595c64fcbf730d603a798817723e859b9c9ead93c6027011a4a18240148606d0d7137f8db035b01d4405d2076e5c3ff38357ef7fcc464463a773972d421229489f8a (Nat.shiftLeft 0x2527949b1e9e5212c3ff16aa677852a05b61302bf20362871b946aedae312703db5e401e3a419d6c77025eaaa06acd6f15f6759c503f09729d69111469567488332f204268247df016148368eab069e0675ba9aa7e29a765d573766cb8c6cfd44555a5b9f3e1ee2e0a386148aa7e947a83ca83003805f80e9a02678e36517352ebdb1f61d56a1634278aaf627ae0598008a64a7fcab700146f35c0f6e95c09a9ca031006df590bd0c9d43e617f89acffba25c32675e9d34539df917a54dd1624eb03157dacd61447dd684d501825686b815e95d13e555d5b25c07653e2834d811c64d25370490126a5b0179c5bf1229af129395a50c2b2b8c9e1a9ae5078fb4383057a6b86c0e3df326954c9af8c4b48ecae227ace7339fd1b3976d61197b68299c3c0da59cdd3f749d19631c8be233908d7294 2460)) 4920)) 9844)) 19688)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0x5373bdc3f4e66335738583ca8a850b67259b2605492d23f09b837a60cd4314d7222b83951345c9575366494c5eb1c75391ba60ba2455cad5b239f64856d858eb5a0d64c8139fb87919e9609ccb7c47b8b86493905451594252f44fdd3be51f048457d5313c2f3599c5789c12835a0025daa57a6fc6429a403588a868c6244884a98b86d48ad82664ab05a8daff71ad38494f0fb41e913cb3445a2b7f06b0c8ce8502a70a2249d6a9983911b5839a08b1761439f44b90f1447e0cb85d61af9954ab92000c1a31e93618acd9059c4622b899c187319122240784904f60fa7287cace327e07383bdc5821e23a2577088437352fa5e0968a4fa96d87b70d3e30c2876a1a5c635a7dfad4f0d34162f240768ecd2736fe82f743a2fb6359f722db5f6a64ea6cf057659c99482d76df95c7555d9a15e48 (Nat.shiftLeft 0x13052a5b633294b8995a7f032c4f0759ecd6d4b092504b16a7d66095fe6011e165b858255bc42c30ede9c09ba1a0a6f4a38c48a19445d591ac49e124d9d15b4920f6bd18514e3144756e90a2a9516d15bff6ff9b209b859ee68103a471d99109f2aa367b2a5549538257084263192a9ede8fed39437f4da93314d6f47757d22cfcd3d33e4a7d3518ece074c1fb0a31fd36ddc30da6d1d1383adc9205545990dea2cd4b9d2637d1c13fac04f6595461fb983e2c7936decf7f9956a407621597be91b458d58d5668b40334d4b1575e74980ecfe7062c4b009f6b78516150469fd2dc06caab8afaa3b6a9ba765a5a5bf56306423a74e63ba5963c29cda3567840c0d023cb9859218d26a896bb984a1bcae0431faed9b9691164af75a26c8a54a940a4680163a988405fca88c705823daa783b5aa469 2460)) (Nat.shiftLeft (Nat.lor 0x87cd22fd849619873c9d3700419863ecabd079c8fea22ac8db219917444043e987fda3125f129d7caa6209fd265a8b5e7cca878e496356154a4f272f3a15d413cb4ef36d7db592ef5e7a1689ec86aa19220e763cc99da6c788e49cb27b0aee2365b3383f606981ee4175ffd3e175ce6a10f782251fe8a705840d642d5ebdc7ef851b40c5f4f7a48f329ece93fa6a298411185bc8275ce779da6893748dac2c98fef8b714cc549935541b5127391496d8e561572f4cdf92d1c791249cf5e23d90194088cf128a0aa357a5e246e69b3e93a530a5e9abe216402d84bc8b935f8618fa1cc98b561d7e956156395882247aaa6ace15d96ba85e01e5734673557f69d011400452dc9b984db87e833c94e04cc9ab7a2a56e378ecfd1481488621117b854b522b529e0a9a7ea5d2906217d93ca4cb6b242 (Nat.shiftLeft 0x7bcddb18c1a4088b4803d0944591953eb8a131857f985e08180dc57316628f2ad125fea14085237407be61d10393f5d11558056650f20503a625c3d73166f116e247975b49cf969eaf78dce5d76a85b1333ecdb53d9c7992f297e086012f85240f629da14ee512a7c0adc8d908e61e0b7c0651d72050ed3384ceb2f5cc7934761992b549f86bc9b4c2850a372d22228914eb4d0df601b2a560ed365cbea3019a5e6458bbe205cd0e29295f80ba992d3c7d0372ee4b6e2918d6b5065e0209b6ba80aa838580265e5a31d53073b172e11a04ca6741a69617d8be6774a0b43d91282830b620b943183a4286487fa1ac7e892f54d9cf0b56e8c2756be0d78501f789e880f70d5275d03859773a46426a290a1229921d7519c3c606803512ad111a2028ec262584880c7452106ceb960f74482a101dd 2460)) 4924)) (Nat.shiftLeft (Nat.lor (Nat.lor 0xbd151b538d447588d707776dd517e2e297767dee93a90ca62d48bc23bb983843a1b446c51a336bdd8f13c74f3468e4d2515067da9ba8d526c91aa369e98d85fb94ce1fe0ada1ef137714ad6f7872dd7ba52e9631ff516f4394f6d23448ad240cf4d389546121949514fdd2af446546f8b8e18173a9d02a7c4136acdc537a8641530b859d9032e87b2c1d75c4b852773c6a87492368d76f4d5b73c4ce0a38d48a863f9a603150ba4288518d050413d0adaa8601024327431d3055e8417023454403803378c3a2326fa1d1977d486f4b990c026ac823a32c29c9934af924f501161ceb57274ea1f225d8335dfe1ab7bfd94e6ea16447541cc9874e48fadfd0ca06c54d652026b69e6aba794e030780f05403ee0b046b097e64aa120e613271200f1c4e7cda05e5db98660e4a437a0816c27981d17 (Nat.shiftLeft 0xcf5f2c3d697981ebe350bd83b203ea7f9e1c04a83a960a5c869b78d7d677377eb532e14c4327e886330c8bc61f15b896988fbc1ea091f22f5f7337ed0c645653987251e442902a3272fa4b69b0272298e264f7999ed83f0119026a2a945e5960024a87b42f9680d8325c7f4a2515c5ac4b202c4c4e7a57e9817c9497b2b9c78d280ce5fa1668ab48fd3353e7ce95369e20839c489a9898a6fa406986a2f9082450119a92016ac6de966470c01e085ea1439b05fd7951e57baa369a167d59e9460e00f8834bb1719e18b224db7968204921144e9b10b5b7d755906e3d3cc7f39bcf414d6cbcf4340fa336d93cc0f980040efeae70fc40d8425d9bb9e3e9fb2dbcb7ba179ac1678154976a9c084ab9cbc4438b1f29cc95b2d3ce1fa2805697cb4d3550f4ce50c822e836fa4ec9c814f675098223 2460)) (Nat.shiftLeft (Nat.lor 0x564647b4190a0894eaa86ceeb02c44cf8aee789ae8c04ea75485d38f879881c21338455ebb46fa4566ad95ae4980e9e2cb8b7f3ae5ffd47866cc38a4b102bfd034569221008ac25801fa2f08745505518127241e250e84c502340550e944d5e7d36c4f4e3a2237d9a6236a2b003afa11ea99adace9943348b96e7576c5d89c32651ab703308f525b90bb67c0a0922f50dde35e0d20643dda6a3b216003c526995701246e121ce67300e7240a7f23c0909887f07c6201047e84656ad5ec4d0b270cfab3ddd4cb759dc869091d1a2328e80496a13a9aaaa6c35c0b9a6da94960aad47a7115f8d67ca0e28cf1ceb94fd3f387065c3831cf834d4cc8b54c65353b1cc8337e87dc43065f09d3a71e999633b9cde4f3943e769ad4228182b5d01aa0e67901edc4b12cc0c19a8e659a3165e9127cf7b3f (Nat.shiftLeft 0x4c580842d0ac92ab19c163363639f2e86cde9b7924d7d3004a934eb8ee85d297c490ea6b0a22452e4db11a941d4bc12b6de13856c3c99e7c44f458918824d07965cc48c72c54e794a15fe156817fa0f5e5b7454c8e3323c9bf23249aa2220c8474ad8ca63216615815401082abcf276cff135a0a1a22008c224689b03a6975360c1c0c9df28a88d18dd4493cefd1e948e423c9b80966638a8116a5ea451dfa73e21185736785a3ed1d95ef4c99471d27b549d7a39b1857e0dedda55cfca555b4d7eb73dd5d451d9494ae3ebcc81192ea2bb24fa91687c84d591f840610d11fec859274246f7795abf64a562a206832d0b6414805e5b9268c15622d264b733a0cd95435b43a92c12b5dd9a5108d590863909a22e313713c56b6998d1f85a1b68272ec8c9862d99b06049e00add4071ad2e6d006a 2460)) 4920)) 9844)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor 0xea8ae32b0a698e05126b49e732dccd233802a928f952ea9a02d6517aa0d1285b359d65d1b1f3e65b53ad6dfaebc1d762c555b6e64cfd31a8d1421d14b042495ab0f9c04242be0ae8aca28e76113c155d14364268c5013a605a7958e9c50317a447310534d6964a53410f08c41b8169e0824acb915a6339a906069b086fcd39f4e76a619b4c33a045c01d0cc016746854dd6755acc86120bc82997a0964a3446b511e49ff88c876f443d0bcaad7a9659d361dd6495b2e7bf7d3600889f5656109091826a579d3054ad12bd0cd44444a9d3254b611fbd5f610aa1585ea947c55b1cb048189a059c138ea45a93b2adcd504b8a5f246d9b0268608c33630d373b8978e5d017c84c6cf8d45d4ac9a1564e385724203f20fb72578584041c406a7d29caaa59c8f01790043b48d796cd1a8060dce470822 (Nat.shiftLeft 0xf3034e2d3838c8321eb5fa57f8a004020260497313ce496dbed93543c30d81d65870dfb16d9dc97012e693422dce53084a7a28c1aaa8b00ed037cd899358cd679a6645f3cd4ead32188d6961a0ec8eaa4198b327d82d28da03c50ab869d1f0b608560c4519e3007a03f5ac0016e37096907d959bc3b596da95da3132cd4cfc577e83905f20b2a66851405d62356bf5f127e29bfa4bf8b212eed49755d498144ece823059ec17af078e2734ae143bdbe79d8dcbb157602f79d4c3d85869c7aa48e0678a098a254e5a563e07889fb9e3a7a18f6816ce3fe97a26b57c511f444f921529dca31292099e4811f0f4c34c714495c49683e10964cc547a9cd8c969c1dc278f26dc913201d826abb015507de21a913a5a491d0a8269f508feb09a7603cf893227676b40ac3994e594734ecb3bb0f9674c5 2464)) (Nat.shiftLeft (Nat.lor 0x2836a7189ca216aa14e8417476b39343d7f3a22c0d7a534003077c48e59f1feb86261329f0abca837e0a48a6280b53fcf1e7281f4c5272974a36269a8a021b014012c8513958653548098ed67c102ea49795adf7bac54491347ddcd707d43120149dd38c0165463da0c7a6a2aa6ec13d3370491c26d906410d145b5bb5a490d5c35c130e2ff22494816640460a9daa26af3441022fdc5671a9511253dd926d0996915ae1df72acb1c2c38bd92b0a6669c7e7e59edc06694f90ad9a193f8462e739977648126f890a8a1e4fd884434e8c022db8d363de94588062310d12ac61ffe76c1e2267466a707e4cc168358f591266f505512a1318c83b2d649060b380352dd536d6d94ea16a514044a9a46c747145a7938c624c21c6258b235359ad013a3be7bb06f54542d607a6a67258fafa21088a8a2 (Nat.shiftLeft 0x8cb9c599b568913a347c12d51cc4142450c0420f094fd578d56d4c1c0bb484504380f383c9951639dcfb433d25f378d49224950275d856356181f6c5de56e55e7d767780eb930c265f60725ffb4c950c31e54a2f2e9567983615f27028c58325926e11625888549b0175d0150959c06210e29dc04eab1984829b10a82a37a8a43725c5e1eb6f5577c5f596865c411fa0f540ed8c724be0b1e03006d84e6621d9633f1c3cc4e0d98182edc777c02625a2de87d708d6fb5bce25562e4c1b331c7fe21c4a8328fc51c0f7e1dc8909f4e79f033f65316829cf8a6c2fc97e59379fe33905003949c1fa455e3f90a4292fac1e46b9766ae593344617895dd974d43ba819c06774cd62b71a554078462be87526f4a504c4536cc06da15c0910bf20237fbd29185363d18ece98b834e1494d7446c16784e 2460)) 4924)) (Nat.shiftLeft (Nat.lor (Nat.lor 0x64cab8c1c79a9a09d28a2290b145b4ee59cf65fb872259841e8b452565a255b3cd474c2d0c767ec0f07f0a5004561b162a952a370ac827ac2c3ce0156b9969568a7155e9ab6951afc7d919f1548d1132340bf57f24f2f341cf29929217486ea7b406d530473e9823aa622fa15204de91917d03f8a0128f2138a4ec63dd9dfe27753694fa62718066178e13214103572c451d0ee578b357c48760157f9467506c4109fdda8f202e89963fd0c924df5a9c80b21f95201151566421cda33104c367eb01af7d5a7343358c9b285547d0d5ab51a396729043eb6180fde7190528709f59a41a9d43251094053a24cf6b605e0cf675a8b6a690fdb04e03689b15de257d1c5f69bde3593be5010740231380102b9c8e2a836891d325c43409601f900064d41027a933257279891ea9f29b9eadeac98192 (Nat.shiftLeft 0x9875d1d847751d5c7531d687501d8c7731dec7301da074b1c9c7781cb873c1d1c7351c8473d1db874d1d6c7791df87361dd076a1c7c72b1ccc7231c8875e1dbc7371d387511cc874f1d0c7461d487591cfc74a1cf87391df47291d707241d207581dc07671db47251cc47771d7c7711cbc7691df072c1d547341c7874c1cb47411dc87621d0876c1d9473b1d907441c707281ce073a1d247561d807761d5076b1ca87401d147661de87201dfc78028b2b6a239c1d88edd287a731f8e6efe1cd91de03390d2742226c9722940ba638bc499843674b991e4b19a347a0a7a884855be07f7e5e4134ded407553dcc30d880d0964404c7c155f751ae1168e7e863871e2cb3eecd7740ecd3993b64ac4e68faa6188a5600342858ca597b492d3374d1e6019c55d525c80f5007ad1087501cee82adf3b2 2460)) (Nat.shiftLeft (Nat.lor 0xc68119b466619a065c19806761a286881a886921a006aa1aac65b198865a1a646a3197c67919cc6831a946981a086641a5c67819786691aa06b51a9869f1abc6a71ad86541a386631ab869a1a5467f1a1c69c1ab069119d468d1a146711a406b21a5065819586a019e86b3199468c1ac467b19ac66719b06841a186591ac06ad1adc6bb1c647161b806ec1b087121bb86bc1b406b91bfc70f1c1470c1b846fd1b906c11b9c6fa1c2c7031bb46d11b686f81ba46d81c5c6d91c086fc1c546e21b1c6d51b346f11b7c6f51b486fe1b386d41ae86cf1c047141c6071a1b006f61b2c6dd1b106c81c287071b8c6c61b706e51c447131bac6bf1b0c6e61ba87001c106d61b786db1c1870d1c206f01b4c6c91ba06b81b306f21c386f41af46fb1bbc6c51be46f71c246be1bcc6d71b287101c6c71d1c (Nat.shiftLeft 0x5ca17305c617085c4170c5be17005bf17045c8171c5c517245cb17345ce174c5dd17785d617685d817505e5175c5cf17645e2178c5df17545e417845e617405e017445dc17485db179c5e817e05fa17dc5eb17d45f317ec5ed17a85f617b060117f860017b85e917c05ff17e45f417c85fd17bc5f117f06021810630185464b190063d183c629185063218e065018d0636184064a187862d18d4611191460e19486241884625194462018886071930633186461a191861c192064f182461218dc63b192463f18f861818a861b18c464d189c60318e863c1898617191c60b18b0616181862e18a060d188c61d18e462b184c62f190c64e182860c1820642187c6411814644194c65719f067719bc65519746a91a746701a906a11a6c67d19f869619d069e1a246b419a866e1a3c66119c868b1a4 2460)) 4920)) 9844)) 19684)) 39372)) 78744)) (by decide) (by decide) (by decide +kernel)

theorem family12719 (t : Nat) : IndexedGood (12719+6720*t) := toIndexed _ (from_seed 12719 (by decide) case12719 t)
