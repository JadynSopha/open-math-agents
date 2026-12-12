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
#print axioms Sun.fastDirect
#print axioms Sun.fastSeed
#print axioms Sun.complete
