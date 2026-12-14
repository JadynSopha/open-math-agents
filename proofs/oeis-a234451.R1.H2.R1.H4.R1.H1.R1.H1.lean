import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Step oeis-a234451.R1.H2.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a234451.R1.H2.R1.H4.R1.H1.R1
-- Credit: @JadynSopha
-- H1 := ∀ n : ℕ, 15000 < n → n ≤ 18750 →     ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧       3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

-- Sun reported numerical verification through 50000. This file proves the range
-- 15001 through 18750 in Lean. The exponent 4060 fills the gaps left by 784, 1110 and 2008.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/250014 (via LTS Wiki)
-- The modular power, prime certificates for the first three exponents, totient
-- recurrence and reflection framework are adapted from the preceding band.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249019
-- New work here includes the carry bound, the 4060 certificate and all witness rows.
-- Factor candidates for 2^4059+1 come from FactorDB. All are checked below.
-- Elaborate the concrete certificate terms as private definitions so Lean
-- can check them sequentially and keep peak memory down.
namespace TotientPowers

private def modPow (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | d + 1, e =>
    ((modPow b m d (e/2))^2 * (if e%2=0 then 1 else b)) % m

private lemma modPow_spec (b m : ℕ) : ∀ d e, e < 2^d →
    modPow b m d e = b^e % m := by
  intro d
  induction d with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    simp [this,modPow]
  | succ d ih =>
    intro e he
    have hsmall : e/2 < 2^d := by rw [pow_succ] at he; omega
    rw [modPow,ih _ hsmall]
    by_cases h : e%2=0
    · rw [if_pos h,mul_one,← Nat.pow_mod,← pow_mul, Nat.div_mul_cancel (by omega : 2 ∣ e)]
    · rw [if_neg h,Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod,← pow_mul,← pow_succ]
      congr 2
      omega

private lemma cubicPrime {n F S P t : ℕ} (hn : 2 ≤ n) (hF : 1 < F)
    (hs : S < F) (hP : P + 1 < F) (ht : 0 < t)
    (hnval : n = (F * P + S) * F + 1)
    (hforbid : ∀ a b : Fin t, (a.val + b.val) % t = S % t →
      (a.val * b.val) % t = P % t → False)
    (hall : ∀ p, p.Prime → p ∣ n → F ∣ p - 1) : n.Prime := by
  have residue (x : ℕ) : x ∣ n → x ≡ 1 [MOD F] := by
    induction x using Nat.recOnMul with
    | zero => intro h; simp at h; omega
    | one => intro _; rfl
    | prime p hp =>
      intro h
      rcases hall p hp h with ⟨k, hk⟩
      have hpe : p = F*k + 1 := by have := hp.one_lt; omega
      rw [hpe]
      simp [Nat.ModEq]
    | mul x y hx hy =>
      intro h
      exact one_mul (1 : ℕ) ▸ (hx (dvd_trans (dvd_mul_right x y) h)).mul
        (hy (dvd_trans (dvd_mul_left y x) h))
  by_contra hnot
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨q, hpq⟩ := hpd
  have hp1 := hp.one_lt
  have hq1 : 1 < q := by
    by_contra! hq
    interval_cases q <;> simp_all
  have hq : q ∣ n := ⟨p, by rwa [mul_comm]⟩
  obtain ⟨a, ha⟩ := hall p hp ⟨q,hpq⟩
  have hpr : p = F*a+1 := by omega
  have hqrmod : q % F = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hF] using residue q hq
  let b := q / F
  have hqr : q = F*b+1 := by dsimp [b]; have := Nat.div_add_mod q F; omega
  have ha0 : a ≠ 0 := by rintro rfl; simp_all
  have hb0 : b ≠ 0 := by intro h; simp [h] at hqr; omega
  have hx : F*(a*b)+(a+b) = F*P+S := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < F)
    nlinarith only [hnval,hpq,hpr,hqr,show n = (F*a+1)*(F*b+1) by rw [← hpr,← hqr,hpq]]
  have hprod : a*b ≤ P := by
    by_contra! he
    have := Nat.mul_le_mul_left F he
    nlinarith
  have hab : a+b ≤ a*b+1 := by
    obtain ⟨a',rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    obtain ⟨b',hbb⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [hbb]
    nlinarith
  have hsum : a+b = S := by
    have h := congrArg (· % F) hx
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (show a+b < F by omega),Nat.mod_eq_of_lt hs] using h
  have hPR : a*b = P := by
    rw [hsum] at hx
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < F) (by omega)
  apply hforbid ⟨a%t,Nat.mod_lt _ ht⟩ ⟨b%t,Nat.mod_lt _ ht⟩
  · dsimp; rw [← Nat.add_mod, hsum]
  · dsimp; rw [← Nat.mul_mod, hPR]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249019 (Pocklington order argument).
private lemma pocklington_step {n q k a r u v p : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hk : 1 ≤ k) (hqk : q ^ k ∣ n - 1)
    (ht1 : a ^ (n - 1) % n = 1)
    (ht2 : a ^ ((n - 1) / q) % n = r)
    (h2a : 0 < r)
    (h2b : u * (r - 1) = v * n + 1)
    (hp : p.Prime) (hpn : p ∣ n) : q ^ k ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < n := by omega
  have hpow1 : (a : ZMod p) ^ (n - 1) = 1 := by
    have hmodn : a ^ (n - 1) ≡ 1 [MOD n] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact ht1
    have hmodp : a ^ (n - 1) ≡ 1 [MOD p] := hmodn.of_dvd hpn
    have hcast := (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 p).mpr hmodp
    simpa using hcast
  have hpow2 : (a : ZMod p) ^ ((n - 1) / q) ≠ 1 := by
    intro heq
    have hr_lt : r < n := by rw [← ht2]; exact Nat.mod_lt _ hn_pos
    have hr_mod : a ^ ((n - 1) / q) ≡ r [MOD n] := by
      rw [Nat.ModEq, ht2, Nat.mod_eq_of_lt hr_lt]
    have h1p : a ^ ((n - 1) / q) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff (a ^ ((n - 1) / q)) 1 p).mp (by simpa using heq)
    have hr_p : r ≡ 1 [MOD p] := (hr_mod.of_dvd hpn).symm.trans h1p
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hr_p
    have hpdvd : p ∣ r - 1 := ⟨r / p, by have hdm := Nat.div_add_mod r p; omega⟩
    have hp_lhs : p ∣ u * (r - 1) := dvd_mul_of_dvd_right hpdvd u
    rw [h2b] at hp_lhs
    have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn v)).mp hp_lhs
    exact hp.not_dvd_one hp1
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hn1_ne : n - 1 ≠ 0 := by omega
    rw [h0, zero_pow hn1_ne] at hpow1
    exact zero_ne_one hpow1
  have hdvd_n1 : orderOf (a : ZMod p) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hpow1
  have hndvd_q : ¬ orderOf (a : ZMod p) ∣ (n - 1) / q := by
    intro hd
    exact hpow2 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hdvd_p1 : orderOf (a : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hd_ne0 : orderOf (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd_p1
    have := hp.two_le
    omega
  have hn1_ne0 : n - 1 ≠ 0 := by omega
  have hqn1 : q ∣ n - 1 := dvd_trans (dvd_pow_self q (by omega)) hqk
  have hdiv_ne0 : (n - 1) / q ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd (by omega) hqn1⟩
  have hfac_ge : (n - 1).factorization q ≤ (orderOf (a : ZMod p)).factorization q := by
    by_contra hlt
    have hle_div : (orderOf (a : ZMod p)).factorization ≤ ((n - 1) / q).factorization := by
      intro r
      rw [Nat.factorization_div hqn1, Finsupp.tsub_apply, hq.factorization, Finsupp.single_apply]
      by_cases hrq : q = r
      · subst hrq; simp only [ite_true]; omega
      · simp only [if_neg hrq, Nat.sub_zero]
        exact (Nat.factorization_le_iff_dvd hd_ne0 hn1_ne0).mpr hdvd_n1 r
    exact hndvd_q ((Nat.factorization_le_iff_dvd hd_ne0 hdiv_ne0).mp hle_div)
  have hk_le : k ≤ (n - 1).factorization q := (hq.pow_dvd_iff_le_factorization hn1_ne0).mp hqk
  have hqk_ord : q ^ k ∣ orderOf (a : ZMod p) :=
    (hq.pow_dvd_iff_le_factorization hd_ne0).mpr (le_trans hk_le hfac_ge)
  exact dvd_trans hqk_ord hdvd_p1

private lemma coprime_of_bezout {a b u v : ℕ} (h : u * a = v * b + 1) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd a b ∣ u * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u
  have hd2 : Nat.gcd a b ∣ v * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v
  rw [h] at hd1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp hd1)

private lemma prime_of_all_dvd_sub_one {n F : ℕ} (hn : 2 ≤ n) (hF : n < F * F)
    (hall : ∀ p, p.Prime → p ∣ n → F ∣ p - 1) : n.Prime := by
  by_contra hnotp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  have hF_dvd : F ∣ n.minFac - 1 := hall n.minFac hp hpn
  have hF_lt : F < n.minFac := by
    have hpos : 0 < n.minFac - 1 := by have := hp.two_le; omega
    have hle := Nat.le_of_dvd hpos hF_dvd
    omega
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
  nlinarith


private lemma evalModPow {b n e d r : ℕ} (hd : e < 2^d)
    (h : modPow b n d e = r) : b^e % n = r :=
  (modPow_spec b n d e hd).symm.trans h

private def certPrime0 : Nat.Prime 2 := by norm_num
private def certPrime1 : Nat.Prime 3 := by norm_num
private def certPrime2 : Nat.Prime 17 := by norm_num
private def certPrime3 : Nat.Prime 19 := by norm_num
private def certPrime4 : Nat.Prime 29 := by norm_num
private def certPrime5 : Nat.Prime 31 := by norm_num
private def certPrime6 : Nat.Prime 37 := by norm_num
private def certPrime9 : Nat.Prime 151 := by norm_num
private def certPrime11 : Nat.Prime 179 := by norm_num
private def certPrime12 : Nat.Prime 181 := by norm_num
private def certPrime13 : Nat.Prime 223 := by norm_num
private def certPrime14 : Nat.Prime 293 := by norm_num
private def certPrime16 : Nat.Prime 347 := by norm_num
private def certPrime17 : Nat.Prime 449 := by norm_num
private def certPrime18 : Nat.Prime 811 := by norm_num
private def certPrime20 : Nat.Prime 881 := by norm_num
private def certPrime21 : Nat.Prime 1013 := by norm_num
private def certPrime22 : Nat.Prime 1373 := by norm_num
private def certPrime23 : Nat.Prime 2179 := by norm_num
private def certPrime24 : Nat.Prime 2281 := by norm_num
private def certPrime25 : Nat.Prime 3257 := by norm_num
private def certPrime26 : Nat.Prime 6971 := by norm_num
private def certPrime27 : Nat.Prime 8963 := by norm_num
private def certPrime28 : Nat.Prime 10559 := by norm_num
private def certPrime29 : Nat.Prime 11317 := by norm_num
private def certPrime31 : Nat.Prime 14561 := by norm_num
private def certPrime33 : Nat.Prime 22153 := by norm_num
private def certPrime35 : Nat.Prime 29501 := by norm_num
private def certPrime36 : Nat.Prime 33751 := by norm_num
private def certPrime37 : Nat.Prime 68713 := by norm_num
private def certPrime38 : Nat.Prime 78137 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime40 : Nat.Prime 177007 := by
  refine prime_of_all_dvd_sub_one (F := 29501) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (177007 - 1) % 177007 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 29501 ^ 1 ∣ p-1 :=
    pocklington_step (n := 177007) (a := 2) (r := 64) (u := 30906) (v := 11)
      (by decide +kernel) certPrime35 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 3) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 29501 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime41 : Nat.Prime 205951 := by
  refine prime_of_all_dvd_sub_one (F := 1373) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (205951 - 1) % 205951 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 1373 ^ 1 ∣ p-1 :=
    pocklington_step (n := 205951) (a := 2) (r := 129614) (u := 151532) (v := 95365)
      (by decide +kernel) certPrime22 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1373 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime42 : Nat.Prime 247531 := by
  refine prime_of_all_dvd_sub_one (F := 8251) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (247531 - 1) % 247531 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 223 ^ 1 ∣ p-1 :=
    pocklington_step (n := 247531) (a := 2) (r := 13394) (u := 117306) (v := 6347)
      (by decide +kernel) certPrime13 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 11) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223 ∣ p-1 := factor0
  have fermat3 : 3 ^ (247531 - 1) % 247531 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor1 : 37 ^ 1 ∣ p-1 :=
    pocklington_step (n := 247531) (a := 3) (r := 208276) (u := 185705) (v := 156254)
      (by decide +kernel) certPrime6 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 223 37 := coprime_of_bezout (u := 1) (v := 6) (by decide +kernel)
  have product1 : 8251 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime43 : Nat.Prime 268771 := by
  refine prime_of_all_dvd_sub_one (F := 8959) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (268771 - 1) % 268771 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 17 ^ 2 ∣ p-1 :=
    pocklington_step (n := 268771) (a := 2) (r := 124172) (u := 157863) (v := 72932)
      (by decide +kernel) certPrime2 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 289 ∣ p-1 := factor0
  have factor1 : 31 ^ 1 ∣ p-1 :=
    pocklington_step (n := 268771) (a := 2) (r := 242201) (u := 21161) (v := 19069)
      (by decide +kernel) certPrime5 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 289 31 := coprime_of_bezout (u := 28) (v := 261) (by decide +kernel)
  have product1 : 8959 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime45 : Nat.Prime 335567 := by
  refine prime_of_all_dvd_sub_one (F := 2179) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (335567 - 1) % 335567 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 2179 ^ 1 ∣ p-1 :=
    pocklington_step (n := 335567) (a := 2) (r := 100770) (u := 292476) (v := 87829)
      (by decide +kernel) certPrime23 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2179 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime49 : Nat.Prime 840943 := by
  refine prime_of_all_dvd_sub_one (F := 14499) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (840943 - 1) % 840943 = 1 := evalModPow (d := 20) (by decide +kernel) (by decide +kernel)
  have factor0 : 179 ^ 1 ∣ p-1 :=
    pocklington_step (n := 840943) (a := 2) (r := 600906) (u := 753215) (v := 538218)
      (by decide +kernel) certPrime11 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 179 ∣ p-1 := factor0
  have factor1 : 3 ^ 4 ∣ p-1 :=
    pocklington_step (n := 840943) (a := 2) (r := 381368) (u := 153191) (v := 69472)
      (by decide +kernel) certPrime1 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 179 81 := coprime_of_bezout (u := 62) (v := 137) (by decide +kernel)
  have product1 : 14499 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime52 : Nat.Prime 1770071 := by
  refine prime_of_all_dvd_sub_one (F := 177007) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1770071 - 1) % 1770071 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 177007 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1770071) (a := 2) (r := 1024) (u := 1366917) (v := 790)
      (by decide +kernel) certPrime40 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 177007 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime53 : Nat.Prime 1963127 := by
  refine prime_of_all_dvd_sub_one (F := 5249) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1963127 - 1) % 1963127 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 181 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1963127) (a := 2) (r := 1624163) (u := 1228083) (v := 1016035)
      (by decide +kernel) certPrime12 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 181 ∣ p-1 := factor0
  have factor1 : 29 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1963127) (a := 2) (r := 917275) (u := 761836) (v := 355969)
      (by decide +kernel) certPrime4 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 181 29 := coprime_of_bezout (u := 25) (v := 156) (by decide +kernel)
  have product1 : 5249 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime54 : Nat.Prime 2031563 := by
  refine prime_of_all_dvd_sub_one (F := 78137) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2031563 - 1) % 2031563 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 78137 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2031563) (a := 2) (r := 67285) (u := 636275) (v := 21073)
      (by decide +kernel) certPrime38 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 78137 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime55 : Nat.Prime 2059511 := by
  refine prime_of_all_dvd_sub_one (F := 205951) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2059511 - 1) % 2059511 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 205951 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2059511) (a := 2) (r := 1024) (u := 612015) (v := 304)
      (by decide +kernel) certPrime41 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 205951 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime56 : Nat.Prime 2342257 := by
  refine prime_of_all_dvd_sub_one (F := 6971) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2342257 - 1) % 2342257 = 1 := evalModPow (d := 22) (by decide +kernel) (by decide +kernel)
  have factor0 : 6971 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2342257) (a := 2) (r := 1838917) (u := 235947) (v := 185243)
      (by decide +kernel) certPrime26 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 6971 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime57 : Nat.Prime 4051709 := by
  refine prime_of_all_dvd_sub_one (F := 3257) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4051709 - 1) % 4051709 = 1 := evalModPow (d := 22) (by decide +kernel) (by decide +kernel)
  have factor0 : 3257 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4051709) (a := 2) (r := 2444789) (u := 1842355) (v := 1111671)
      (by decide +kernel) certPrime25 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 11) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3257 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime58 : Nat.Prime 4837879 := by
  refine prime_of_all_dvd_sub_one (F := 268771) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4837879 - 1) % 4837879 = 1 := evalModPow (d := 23) (by decide +kernel) (by decide +kernel)
  have factor0 : 268771 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4837879) (a := 2) (r := 262144) (u := 4593035) (v := 248876)
      (by decide +kernel) certPrime43 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 268771 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime59 : Nat.Prime 9658709 := by
  refine prime_of_all_dvd_sub_one (F := 22153) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (9658709 - 1) % 9658709 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 22153 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9658709) (a := 2) (r := 2143143) (u := 3454132) (v := 766427)
      (by decide +kernel) certPrime33 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 22153 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime60 : Nat.Prime 9858517 := by
  refine prime_of_all_dvd_sub_one (F := 821543) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (9858517 - 1) % 9858517 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 1013 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9858517) (a := 2) (r := 9603584) (u := 1533957) (v := 1494290)
      (by decide +kernel) certPrime21 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1013 ∣ p-1 := factor0
  have factor1 : 811 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9858517) (a := 2) (r := 6717486) (u := 4141668) (v := 2822087)
      (by decide +kernel) certPrime18 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1013 811 := coprime_of_bezout (u := 269) (v := 336) (by decide +kernel)
  have product1 : 821543 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime61 : Nat.Prime 15705017 := by
  refine prime_of_all_dvd_sub_one (F := 1963127) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (15705017 - 1) % 15705017 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 1963127 ^ 1 ∣ p-1 :=
    pocklington_step (n := 15705017) (a := 2) (r := 256) (u := 12440837) (v := 202)
      (by decide +kernel) certPrime53 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1963127 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime62 : Nat.Prime 73215361 := by
  refine prime_of_all_dvd_sub_one (F := 28544) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (73215361 - 1) % 73215361 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor0 : 223 ^ 1 ∣ p-1 :=
    pocklington_step (n := 73215361) (a := 2) (r := 60794668) (u := 65041641) (v := 54007586)
      (by decide +kernel) certPrime13 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223 ∣ p-1 := factor0
  have fermat11 : 11 ^ (73215361 - 1) % 73215361 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor1 : 2 ^ 7 ∣ p-1 :=
    pocklington_step (n := 73215361) (a := 11) (r := 73215360) (u := 36607680) (v := 36607679)
      (by decide +kernel) certPrime0 (by decide +kernel) (by decide +kernel) fermat11 (evalModPow (d := 26) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 223 128 := coprime_of_bezout (u := 31) (v := 54) (by decide +kernel)
  have product1 : 28544 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime63 : Nat.Prime 109227967 := by
  refine prime_of_all_dvd_sub_one (F := 791507) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (109227967 - 1) % 109227967 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor0 : 2281 ^ 1 ∣ p-1 :=
    pocklington_step (n := 109227967) (a := 2) (r := 42737312) (u := 63013620) (v := 24655157)
      (by decide +kernel) certPrime24 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 16) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2281 ∣ p-1 := factor0
  have factor1 : 347 ^ 1 ∣ p-1 :=
    pocklington_step (n := 109227967) (a := 2) (r := 54346043) (u := 73708286) (v := 36673333)
      (by decide +kernel) certPrime16 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 2281 347 := coprime_of_bezout (u := 279) (v := 1834) (by decide +kernel)
  have product1 : 791507 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime64 : Nat.Prime 144877933 := by
  refine prime_of_all_dvd_sub_one (F := 4024387) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (144877933 - 1) % 144877933 = 1 := evalModPow (d := 28) (by decide +kernel) (by decide +kernel)
  have factor0 : 8963 ^ 1 ∣ p-1 :=
    pocklington_step (n := 144877933) (a := 2) (r := 103710266) (u := 34300539) (v := 24553898)
      (by decide +kernel) certPrime27 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 8963 ∣ p-1 := factor0
  have factor1 : 449 ^ 1 ∣ p-1 :=
    pocklington_step (n := 144877933) (a := 2) (r := 18355184) (u := 82636965) (v := 10469618)
      (by decide +kernel) certPrime17 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 8963 449 := coprime_of_bezout (u := 132) (v := 2635) (by decide +kernel)
  have product1 : 4024387 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime65 : Nat.Prime 223259497 := by
  refine prime_of_all_dvd_sub_one (F := 9302479) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (223259497 - 1) % 223259497 = 1 := evalModPow (d := 28) (by decide +kernel) (by decide +kernel)
  have factor0 : 10559 ^ 1 ∣ p-1 :=
    pocklington_step (n := 223259497) (a := 2) (r := 188394336) (u := 117413593) (v := 99077782)
      (by decide +kernel) certPrime28 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 15) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 10559 ∣ p-1 := factor0
  have factor1 : 881 ^ 1 ∣ p-1 :=
    pocklington_step (n := 223259497) (a := 2) (r := 216423263) (u := 181143511) (v := 175596873)
      (by decide +kernel) certPrime20 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 18) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 10559 881 := coprime_of_bezout (u := 271) (v := 3248) (by decide +kernel)
  have product1 : 9302479 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime66 : Nat.Prime 232218193 := by
  refine prime_of_all_dvd_sub_one (F := 4837879) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (232218193 - 1) % 232218193 = 1 := evalModPow (d := 28) (by decide +kernel) (by decide +kernel)
  have factor0 : 4837879 ^ 1 ∣ p-1 :=
    pocklington_step (n := 232218193) (a := 2) (r := 53920654) (u := 67063634) (v := 15572057)
      (by decide +kernel) certPrime58 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 6) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4837879 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime68 : Nat.Prime 1363396283 := by
  refine prime_of_all_dvd_sub_one (F := 2059511) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1363396283 - 1) % 1363396283 = 1 := evalModPow (d := 31) (by decide +kernel) (by decide +kernel)
  have factor0 : 2059511 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1363396283) (a := 2) (r := 1126788932) (u := 1263258681) (v := 1044029470)
      (by decide +kernel) certPrime55 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 10) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2059511 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime69 : Nat.Prime 1564303511 := by
  refine prime_of_all_dvd_sub_one (F := 2031563) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1564303511 - 1) % 1564303511 = 1 := evalModPow (d := 31) (by decide +kernel) (by decide +kernel)
  have factor0 : 2031563 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1564303511) (a := 2) (r := 302151372) (u := 950813866) (v := 183653435)
      (by decide +kernel) certPrime54 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 10) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2031563 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime70 : Nat.Prime 3715491089 := by
  refine prime_of_all_dvd_sub_one (F := 232218193) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (3715491089 - 1) % 3715491089 = 1 := evalModPow (d := 32) (by decide +kernel) (by decide +kernel)
  have factor0 : 232218193 ^ 1 ∣ p-1 :=
    pocklington_step (n := 3715491089) (a := 2) (r := 65536) (u := 3500391170) (v := 61741)
      (by decide +kernel) certPrime66 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 232218193 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime71 : Nat.Prime 11389322981 := by
  refine prime_of_all_dvd_sub_one (F := 2198711) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (11389322981 - 1) % 11389322981 = 1 := evalModPow (d := 34) (by decide +kernel) (by decide +kernel)
  have factor0 : 14561 ^ 1 ∣ p-1 :=
    pocklington_step (n := 11389322981) (a := 2) (r := 6047044770) (u := 11032590519) (v := 5857641310)
      (by decide +kernel) certPrime31 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 14561 ∣ p-1 := factor0
  have factor1 : 151 ^ 1 ∣ p-1 :=
    pocklington_step (n := 11389322981) (a := 2) (r := 10157922391) (u := 1840942544) (v := 1641901939)
      (by decide +kernel) certPrime9 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 27) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 14561 151 := coprime_of_bezout (u := 79) (v := 7618) (by decide +kernel)
  have product1 : 2198711 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime72 : Nat.Prime 49106713081 := by
  refine prime_of_all_dvd_sub_one (F := 4051709) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (49106713081 - 1) % 49106713081 = 1 := evalModPow (d := 36) (by decide +kernel) (by decide +kernel)
  have factor0 : 4051709 ^ 1 ∣ p-1 :=
    pocklington_step (n := 49106713081) (a := 2) (r := 14774077134) (u := 43224878912) (v := 13004488695)
      (by decide +kernel) certPrime57 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4051709 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime73 : Nat.Prime 219256122131 := by
  refine prime_of_all_dvd_sub_one (F := 98321131) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (219256122131 - 1) % 219256122131 = 1 := evalModPow (d := 38) (by decide +kernel) (by decide +kernel)
  have factor0 : 335567 ^ 1 ∣ p-1 :=
    pocklington_step (n := 219256122131) (a := 3) (r := 208399723861) (u := 134624397269) (v := 127958512369)
      (by decide +kernel) certPrime45 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 335567 ∣ p-1 := factor0
  have factor1 : 293 ^ 1 ∣ p-1 :=
    pocklington_step (n := 219256122131) (a := 3) (r := 198591088661) (u := 161694753801) (v := 146454917089)
      (by decide +kernel) certPrime14 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 30) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 335567 293 := coprime_of_bezout (u := 268) (v := 306935) (by decide +kernel)
  have product1 : 98321131 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime74 : Nat.Prime 1091227530649 := by
  refine prime_of_all_dvd_sub_one (F := 1770071) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1091227530649 - 1) % 1091227530649 = 1 := evalModPow (d := 40) (by decide +kernel) (by decide +kernel)
  have factor0 : 1770071 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1091227530649) (a := 2) (r := 232621136507) (u := 431676625652) (v := 92022153439)
      (by decide +kernel) certPrime52 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1770071 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime75 : Nat.Prime 1396623274121 := by
  refine prime_of_all_dvd_sub_one (F := 144877933) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1396623274121 - 1) % 1396623274121 = 1 := evalModPow (d := 41) (by decide +kernel) (by decide +kernel)
  have factor0 : 144877933 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1396623274121) (a := 2) (r := 158340112123) (u := 245487368518) (v := 27831769795)
      (by decide +kernel) certPrime64 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 144877933 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime77 : Nat.Prime 10276957080911 := by
  refine prime_of_all_dvd_sub_one (F := 79053516007) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (10276957080911 - 1) % 10276957080911 = 1 := evalModPow (d := 44) (by decide +kernel) (by decide +kernel)
  have factor0 : 2342257 ^ 1 ∣ p-1 :=
    pocklington_step (n := 10276957080911) (a := 2) (r := 3719467033736) (u := 1427250087195) (v := 516554618884)
      (by decide +kernel) certPrime56 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 23) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2342257 ∣ p-1 := factor0
  have factor1 : 33751 ^ 1 ∣ p-1 :=
    pocklington_step (n := 10276957080911) (a := 2) (r := 6551375806010) (u := 2266373892421) (v := 1444772705508)
      (by decide +kernel) certPrime36 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 29) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 2342257 33751 := coprime_of_bezout (u := 24556) (v := 1704141) (by decide +kernel)
  have product1 : 79053516007 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime78 : Nat.Prime 27620616419603 := by
  refine prime_of_all_dvd_sub_one (F := 57783716359) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (27620616419603 - 1) % 27620616419603 = 1 := evalModPow (d := 45) (by decide +kernel) (by decide +kernel)
  have factor0 : 840943 ^ 1 ∣ p-1 :=
    pocklington_step (n := 27620616419603) (a := 2) (r := 22177257177883) (u := 17970621272562) (v := 14429043999361)
      (by decide +kernel) certPrime49 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 25) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 840943 ∣ p-1 := factor0
  have factor1 : 68713 ^ 1 ∣ p-1 :=
    pocklington_step (n := 27620616419603) (a := 2) (r := 25977053895222) (u := 14503557759704) (v := 13640524739661)
      (by decide +kernel) certPrime37 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 29) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 840943 68713 := coprime_of_bezout (u := 66390) (v := 812513) (by decide +kernel)
  have product1 : 57783716359 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime79 : Nat.Prime 288261499551551 := by
  refine prime_of_all_dvd_sub_one (F := 223259497) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (288261499551551 - 1) % 288261499551551 = 1 := evalModPow (d := 49) (by decide +kernel) (by decide +kernel)
  have factor0 : 223259497 ^ 1 ∣ p-1 :=
    pocklington_step (n := 288261499551551) (a := 2) (r := 72431615721676) (u := 72294500843979) (v := 18165476527624)
      (by decide +kernel) certPrime65 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 21) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223259497 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime80 : Nat.Prime 3411949750862453 := by
  refine prime_of_all_dvd_sub_one (F := 10276957080911) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (3411949750862453 - 1) % 3411949750862453 = 1 := evalModPow (d := 52) (by decide +kernel) (by decide +kernel)
  have factor0 : 10276957080911 ^ 1 ∣ p-1 :=
    pocklington_step (n := 3411949750862453) (a := 2) (r := 1637665319748601) (u := 476734370060969) (v := 228822638546683)
      (by decide +kernel) certPrime77 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 10276957080911 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime82 : Nat.Prime 9298550656100294243 := by
  refine prime_of_all_dvd_sub_one (F := 3715491089) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (9298550656100294243 - 1) % 9298550656100294243 = 1 := evalModPow (d := 64) (by decide +kernel) (by decide +kernel)
  have factor0 : 3715491089 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9298550656100294243) (a := 2) (r := 4006883473574209095) (u := 2720222774460056184) (v := 1172184363191430565)
      (by decide +kernel) certPrime70 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 32) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3715491089 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime83 : Nat.Prime 11524858912584067291 := by
  refine prime_of_all_dvd_sub_one (F := 49106713081) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (11524858912584067291 - 1) % 11524858912584067291 = 1 := evalModPow (d := 64) (by decide +kernel) (by decide +kernel)
  have factor0 : 49106713081 ^ 1 ∣ p-1 :=
    pocklington_step (n := 11524858912584067291) (a := 2) (r := 6406128475729991047) (u := 1091425579062017161) (v := 606672284164353455)
      (by decide +kernel) certPrime72 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 28) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 49106713081 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime84 : Nat.Prime 17183116922032061537 := by
  refine prime_of_all_dvd_sub_one (F := 27620616419603) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (17183116922032061537 - 1) % 17183116922032061537 = 1 := evalModPow (d := 64) (by decide +kernel) (by decide +kernel)
  have factor0 : 27620616419603 ^ 1 ∣ p-1 :=
    pocklington_step (n := 17183116922032061537) (a := 2) (r := 16716276838556049359) (u := 16480439161658702868) (v := 16032689802281112439)
      (by decide +kernel) certPrime78 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 27620616419603 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime85 : Nat.Prime 19630869465715458191 := by
  refine prime_of_all_dvd_sub_one (F := 15429555734711) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (19630869465715458191 - 1) % 19630869465715458191 = 1 := evalModPow (d := 65) (by decide +kernel) (by decide +kernel)
  have factor0 : 1363396283 ^ 1 ∣ p-1 :=
    pocklington_step (n := 19630869465715458191) (a := 2) (r := 6860691680500048191) (u := 8331160162753115985) (v := 2911614348887454739)
      (by decide +kernel) certPrime68 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 34) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1363396283 ∣ p-1 := factor0
  have factor1 : 11317 ^ 1 ∣ p-1 :=
    pocklington_step (n := 19630869465715458191) (a := 2) (r := 17130661357639988157) (u := 12518869750036898850) (v := 10924453379042897689)
      (by decide +kernel) certPrime29 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 51) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1363396283 11317 := coprime_of_bezout (u := 3410) (v := 410813937) (by decide +kernel)
  have product1 : 15429555734711 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime87 : Nat.Prime 95793901205214230429 := by
  refine prime_of_all_dvd_sub_one (F := 3411949750862453) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (95793901205214230429 - 1) % 95793901205214230429 = 1 := evalModPow (d := 67) (by decide +kernel) (by decide +kernel)
  have factor0 : 3411949750862453 ^ 1 ∣ p-1 :=
    pocklington_step (n := 95793901205214230429) (a := 2) (r := 24258301651725852655) (u := 86481534559280257983) (v := 21900090989602400389)
      (by decide +kernel) certPrime80 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 15) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3411949750862453 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime88 : Nat.Prime 137464935376256492297 := by
  refine prime_of_all_dvd_sub_one (F := 17183116922032061537) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (137464935376256492297 - 1) % 137464935376256492297 = 1 := evalModPow (d := 67) (by decide +kernel) (by decide +kernel)
  have factor0 : 17183116922032061537 ^ 1 ∣ p-1 :=
    pocklington_step (n := 137464935376256492297) (a := 2) (r := 256) (u := 52290583260772077462) (v := 97)
      (by decide +kernel) certPrime84 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 17183116922032061537 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime89 : Nat.Prime 433609232242339480009 := by
  refine prime_of_all_dvd_sub_one (F := 95220546874553) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (433609232242339480009 - 1) % 433609232242339480009 = 1 := evalModPow (d := 69) (by decide +kernel) (by decide +kernel)
  have factor0 : 9858517 ^ 1 ∣ p-1 :=
    pocklington_step (n := 433609232242339480009) (a := 2) (r := 177558716777101748255) (u := 97989857372659032602) (v := 40125883026716726323)
      (by decide +kernel) certPrime60 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 9858517 ∣ p-1 := factor0
  have factor1 : 9658709 ^ 1 ∣ p-1 :=
    pocklington_step (n := 433609232242339480009) (a := 2) (r := 361972384371385184423) (u := 100261703676729847556) (v := 83697405964640516959)
      (by decide +kernel) certPrime59 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 9858517 9658709 := coprime_of_bezout (u := 4034404) (v := 4117863) (by decide +kernel)
  have product1 : 95220546874553 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime90 : Nat.Prime 4340301546362831119363 := by
  refine prime_of_all_dvd_sub_one (F := 1715427078610439) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (4340301546362831119363 - 1) % 4340301546362831119363 = 1 := evalModPow (d := 72) (by decide +kernel) (by decide +kernel)
  have factor0 : 109227967 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4340301546362831119363) (a := 3) (r := 359341501279321609189) (u := 4167252119055976632541) (v := 345014422771128571889)
      (by decide +kernel) certPrime63 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 109227967 ∣ p-1 := factor0
  have factor1 : 15705017 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4340301546362831119363) (a := 3) (r := 898530431684408315914) (u := 1515642159410140573759) (v := 313768660823834238482)
      (by decide +kernel) certPrime61 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 48) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 109227967 15705017 := coprime_of_bezout (u := 5515096) (v := 38357343) (by decide +kernel)
  have product1 : 1715427078610439 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime91 : Nat.Prime 359536923665754964581979 := by
  refine prime_of_all_dvd_sub_one (F := 1091227530649) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (359536923665754964581979 - 1) % 359536923665754964581979 = 1 := evalModPow (d := 79) (by decide +kernel) (by decide +kernel)
  have factor0 : 1091227530649 ^ 1 ∣ p-1 :=
    pocklington_step (n := 359536923665754964581979) (a := 2) (r := 265766100456942419478026) (u := 201100783676781477741333) (v := 148651689322177773613556)
      (by decide +kernel) certPrime74 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 39) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1091227530649 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime92 : Nat.Prime 1276677770900412638227817 := by
  refine prime_of_all_dvd_sub_one (F := 11524858912584067291) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1276677770900412638227817 - 1) % 1276677770900412638227817 = 1 := evalModPow (d := 81) (by decide +kernel) (by decide +kernel)
  have factor0 : 11524858912584067291 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1276677770900412638227817) (a := 2) (r := 423278011871776960172133) (u := 763919676653148694929205) (v := 253274874313370077892027)
      (by decide +kernel) certPrime83 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 11524858912584067291 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime93 : Nat.Prime 3179222890800833067425989 := by
  refine prime_of_all_dvd_sub_one (F := 433609232242339480009) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (3179222890800833067425989 - 1) % 3179222890800833067425989 = 1 := evalModPow (d := 82) (by decide +kernel) (by decide +kernel)
  have factor0 : 433609232242339480009 ^ 1 ∣ p-1 :=
    pocklington_step (n := 3179222890800833067425989) (a := 2) (r := 696355349596526808422552) (u := 994888649391957260679262) (v := 217913640236290679785149)
      (by decide +kernel) certPrime89 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 433609232242339480009 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime94 : Nat.Prime 38334890459707300578029411 := by
  refine prime_of_all_dvd_sub_one (F := 15906593551745767874701) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (38334890459707300578029411 - 1) % 38334890459707300578029411 = 1 := evalModPow (d := 85) (by decide +kernel) (by decide +kernel)
  have factor0 : 1396623274121 ^ 1 ∣ p-1 :=
    pocklington_step (n := 38334890459707300578029411) (a := 2) (r := 22296835838975184657211615) (u := 604274716304565786872832) (v := 351466092364284238884277)
      (by decide +kernel) certPrime75 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 45) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1396623274121 ∣ p-1 := factor0
  have factor1 : 11389322981 ^ 1 ∣ p-1 :=
    pocklington_step (n := 38334890459707300578029411) (a := 2) (r := 29155160854030892596022808) (u := 10803459013204106194689340) (v := 8216446728625933894021889)
      (by decide +kernel) certPrime71 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 52) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1396623274121 11389322981 := coprime_of_bezout (u := 10783560260) (v := 1322341219239) (by decide +kernel)
  have product1 : 15906593551745767874701 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime95 : Nat.Prime 5437119521861678005855981879 := by
  refine prime_of_all_dvd_sub_one (F := 137464935376256492297) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (5437119521861678005855981879 - 1) % 5437119521861678005855981879 = 1 := evalModPow (d := 93) (by decide +kernel) (by decide +kernel)
  have factor0 : 137464935376256492297 ^ 1 ∣ p-1 :=
    pocklington_step (n := 5437119521861678005855981879) (a := 2) (r := 866346988592579437249419113) (u := 536119258134893083963679158) (v := 85424884066668216529917705)
      (by decide +kernel) certPrime88 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 26) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 137464935376256492297 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime97 : Nat.Prime 511804017852681310526505413177 := by
  refine prime_of_all_dvd_sub_one (F := 3179222890800833067425989) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (511804017852681310526505413177 - 1) % 511804017852681310526505413177 = 1 := evalModPow (d := 99) (by decide +kernel) (by decide +kernel)
  have factor0 : 3179222890800833067425989 ^ 1 ∣ p-1 :=
    pocklington_step (n := 511804017852681310526505413177) (a := 2) (r := 242777917707098240527582042755) (u := 336540322856595338203237914503) (v := 159640323165881787343253045493)
      (by decide +kernel) certPrime93 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 18) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3179222890800833067425989 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime99 : Nat.Prime 25865330291713695951513306330987067 := by
  refine prime_of_all_dvd_sub_one (F := 450928475834616154795561) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (25865330291713695951513306330987067 - 1) % 25865330291713695951513306330987067 = 1 := evalModPow (d := 115) (by decide +kernel) (by decide +kernel)
  have factor0 : 288261499551551 ^ 1 ∣ p-1 :=
    pocklington_step (n := 25865330291713695951513306330987067) (a := 2) (r := 5630490385223044959487431112753695) (u := 23650430206119747185608657323015276) (v := 5148340205986336320871806093853829)
      (by decide +kernel) certPrime79 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 67) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 288261499551551 ∣ p-1 := factor0
  have factor1 : 1564303511 ^ 1 ∣ p-1 :=
    pocklington_step (n := 25865330291713695951513306330987067) (a := 2) (r := 19718805293138608002647360688939696) (u := 6327054569826589256980747142283657) (v := 4823520741254269858501215710743442)
      (by decide +kernel) certPrime69 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 84) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 288261499551551 1564303511 := coprime_of_bezout (u := 1545085331) (v := 284720075942580) (by decide +kernel)
  have product1 : 450928475834616154795561 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime100 : Nat.Prime 4765574867890684735636926678881432124028499 := by
  refine prime_of_all_dvd_sub_one (F := 38334890459707300578029411) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4765574867890684735636926678881432124028499 - 1) % 4765574867890684735636926678881432124028499 = 1 := evalModPow (d := 142) (by decide +kernel) (by decide +kernel)
  have factor0 : 38334890459707300578029411 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4765574867890684735636926678881432124028499) (a := 2) (r := 1272757019022647948535931068481707406603849) (u := 4500495709545960519104918714872935614672563) (v := 1201961497237215639905117536073877776372077)
      (by decide +kernel) certPrime94 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 57) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 38334890459707300578029411 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime102 : Nat.Prime 103024048370501198337324673288399958339713137079 := by
  refine prime_of_all_dvd_sub_one (F := 25865330291713695951513306330987067) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (103024048370501198337324673288399958339713137079 - 1) % 103024048370501198337324673288399958339713137079 = 1 := evalModPow (d := 157) (by decide +kernel) (by decide +kernel)
  have factor0 : 25865330291713695951513306330987067 ^ 1 ∣ p-1 :=
    pocklington_step (n := 103024048370501198337324673288399958339713137079) (a := 2) (r := 12603631178531504365671384922591406508718746289) (u := 21350125516779325205450074748595893586386353197) (v := 2611905782047379152023524924059764983641379465)
      (by decide +kernel) certPrime99 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 42) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 25865330291713695951513306330987067 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime103 : Nat.Prime 194614606364733053559750134140563751878025070579 := by
  refine prime_of_all_dvd_sub_one (F := 182538634150247706463759369628664494413) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (194614606364733053559750134140563751878025070579 - 1) % 194614606364733053559750134140563751878025070579 = 1 := evalModPow (d := 158) (by decide +kernel) (by decide +kernel)
  have factor0 : 19630869465715458191 ^ 1 ∣ p-1 :=
    pocklington_step (n := 194614606364733053559750134140563751878025070579) (a := 2) (r := 98259579441259153001704458625039868353680055311) (u := 31970919242354761526405955918937675435215123708) (v := 16141897762888130403171877962378842006484059101)
      (by decide +kernel) certPrime85 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 94) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 19630869465715458191 ∣ p-1 := factor0
  have factor1 : 9298550656100294243 ^ 1 ∣ p-1 :=
    pocklington_step (n := 194614606364733053559750134140563751878025070579) (a := 2) (r := 50655187865432637734953770508226953317547205566) (u := 69475447531210364203501342838821374438249402731) (v := 18083390103478970425601987708274604785655856266)
      (by decide +kernel) certPrime82 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 95) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 19630869465715458191 9298550656100294243 := coprime_of_bezout (u := 8563764707889181868) (v := 18079607600500888209) (by decide +kernel)
  have product1 : 182538634150247706463759369628664494413 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime104 : Nat.Prime 20493495920905043950407650450918171260318303154708405513 := by
  refine prime_of_all_dvd_sub_one (F := 5437119521861678005855981879) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (20493495920905043950407650450918171260318303154708405513 - 1) % 20493495920905043950407650450918171260318303154708405513 = 1 := evalModPow (d := 184) (by decide +kernel) (by decide +kernel)
  have factor0 : 5437119521861678005855981879 ^ 1 ∣ p-1 :=
    pocklington_step (n := 20493495920905043950407650450918171260318303154708405513) (a := 3) (r := 20108234473857587406278122985643141773316312859316962320) (u := 15269242703567776281102827719101844630959696655935075684) (v := 14982193067819950855595045708695048220080546469360024515)
      (by decide +kernel) certPrime95 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 92) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 5437119521861678005855981879 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime105 : Nat.Prime 44367700674110561467213850972770293767462491307345678065875601 := by
  refine prime_of_all_dvd_sub_one (F := 194614606364733053559750134140563751878025070579) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (44367700674110561467213850972770293767462491307345678065875601 - 1) % 44367700674110561467213850972770293767462491307345678065875601 = 1 := evalModPow (d := 205) (by decide +kernel) (by decide +kernel)
  have factor0 : 194614606364733053559750134140563751878025070579 ^ 1 ∣ p-1 :=
    pocklington_step (n := 44367700674110561467213850972770293767462491307345678065875601) (a := 3) (r := 17896151157755705736752252218116729556045086189276247976912167) (u := 18738811388818047612471532081021047611716823786113285723590359) (v := 7558485024820022741451740421872982380644473301817115994456793)
      (by decide +kernel) certPrime103 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 48) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 194614606364733053559750134140563751878025070579 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime107 : Nat.Prime 2522512421313900716825536885489682816398657256409435781861122280937381761 := by
  refine prime_of_all_dvd_sub_one (F := 4765574867890684735636926678881432124028499) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2522512421313900716825536885489682816398657256409435781861122280937381761 - 1) % 2522512421313900716825536885489682816398657256409435781861122280937381761 = 1 := evalModPow (d := 241) (by decide +kernel) (by decide +kernel)
  have factor0 : 4765574867890684735636926678881432124028499 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2522512421313900716825536885489682816398657256409435781861122280937381761) (a := 2) (r := 862039222199042640192350054156661195453117818323528989964494520915492798) (u := 283036647662610931983727598248436938875823442447063270781301075247565483) (v := 96724475781893375119041630432473300708754119188734169105143767515173950)
      (by decide +kernel) certPrime100 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 99) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4765574867890684735636926678881432124028499 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime109 : Nat.Prime 263795137141972062662153089796643209248594977992548695676123709277694006006523 := by
  refine prime_of_all_dvd_sub_one (F := 103024048370501198337324673288399958339713137079) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (263795137141972062662153089796643209248594977992548695676123709277694006006523 - 1) % 263795137141972062662153089796643209248594977992548695676123709277694006006523 = 1 := evalModPow (d := 258) (by decide +kernel) (by decide +kernel)
  have factor0 : 103024048370501198337324673288399958339713137079 ^ 1 ∣ p-1 :=
    pocklington_step (n := 263795137141972062662153089796643209248594977992548695676123709277694006006523) (a := 2) (r := 218171112078115766551478538521009488412270806732176844886009371671484652161923) (u := 176869336361287595223262215576395073434957684265794516379159456563839958582894) (v := 146279344738992864351078971426191167273159860995261814358385760500280811309729)
      (by decide +kernel) certPrime102 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 102) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 103024048370501198337324673288399958339713137079 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime110 : Nat.Prime 293871382506952011533037035969518970427204683596378965535499016882750133696091 := by
  refine prime_of_all_dvd_sub_one (F := 459012798261987863527145613166447577416774709843) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (293871382506952011533037035969518970427204683596378965535499016882750133696091 - 1) % 293871382506952011533037035969518970427204683596378965535499016882750133696091 = 1 := evalModPow (d := 258) (by decide +kernel) (by decide +kernel)
  have factor0 : 1276677770900412638227817 ^ 1 ∣ p-1 :=
    pocklington_step (n := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (a := 2) (r := 89127770386749693189651014081419317092657466115615272558407227602567248055604) (u := 252190889666131352268101356973004075821280461400298007836396854305537220323668) (v := 76486561964778403346029297976265312477079267260371967494841043445782036748833)
      (by decide +kernel) certPrime92 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 178) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1276677770900412638227817 ∣ p-1 := factor0
  have factor1 : 359536923665754964581979 ^ 1 ∣ p-1 :=
    pocklington_step (n := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (a := 2) (r := 112196440272530255380181203108959096591253801932887616006293942548297852534033) (u := 46356547012249839152910195995034424705912633679834927084666872903731890274619) (v := 17698353319509056935572734647283167525145429426069448214588369132092316482877)
      (by decide +kernel) certPrime91 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 180) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1276677770900412638227817 359536923665754964581979 := coprime_of_bezout (u := 203483059788558457525525) (v := 722546926580369600183956) (by decide +kernel)
  have product1 : 459012798261987863527145613166447577416774709843 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime111 : Nat.Prime 1582770822851832375972918538779859255491569867955292174056742255666164036039139 := by
  refine prime_of_all_dvd_sub_one (F := 263795137141972062662153089796643209248594977992548695676123709277694006006523) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1582770822851832375972918538779859255491569867955292174056742255666164036039139 - 1) % 1582770822851832375972918538779859255491569867955292174056742255666164036039139 = 1 := evalModPow (d := 260) (by decide +kernel) (by decide +kernel)
  have factor0 : 263795137141972062662153089796643209248594977992548695676123709277694006006523 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1582770822851832375972918538779859255491569867955292174056742255666164036039139) (a := 2) (r := 64) (u := 728577045439732363543089486105014577924690891598467826153103578005059635637064) (v := 29)
      (by decide +kernel) certPrime109 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 3) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 263795137141972062662153089796643209248594977992548695676123709277694006006523 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime112 : Nat.Prime 6569219371254732517358520700675274065542933944782036355798878299758337821064139 := by
  refine prime_of_all_dvd_sub_one (F := 49027703522611453699234489659729618648820730962933) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (6569219371254732517358520700675274065542933944782036355798878299758337821064139 - 1) % 6569219371254732517358520700675274065542933944782036355798878299758337821064139 = 1 := evalModPow (d := 262) (by decide +kernel) (by decide +kernel)
  have factor0 : 511804017852681310526505413177 ^ 1 ∣ p-1 :=
    pocklington_step (n := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (a := 2) (r := 4333058935131626866590117711030894899000733202921320804562994190061724700296102) (u := 141192768209099500244848482330965482382014387910348721772378529279343104570729) (v := 93130789411825208945981392506798510690885345804752932667065424073370702731652)
      (by decide +kernel) certPrime97 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 164) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 511804017852681310526505413177 ∣ p-1 := factor0
  have factor1 : 95793901205214230429 ^ 1 ∣ p-1 :=
    pocklington_step (n := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (a := 2) (r := 4920389543668153839286335830761425773319162593363833952429438091070508362892908) (u := 6499634975880903115580113434460777825511134702888993262162802376784881256758488) (v := 4868270362978582010524195845332795112933897335775485970009266869284191706935285)
      (by decide +kernel) certPrime87 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 196) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 511804017852681310526505413177 95793901205214230429 := coprime_of_bezout (u := 15556610171192913059) (v := 83115266103715579588674991698) (by decide +kernel)
  have product1 : 49027703522611453699234489659729618648820730962933 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime113 : Nat.Prime 92795427326706862163193643806041725736672663017751811620361610403349054728021467 := by
  refine prime_of_all_dvd_sub_one (F := 2522512421313900716825536885489682816398657256409435781861122280937381761) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (92795427326706862163193643806041725736672663017751811620361610403349054728021467 - 1) % 92795427326706862163193643806041725736672663017751811620361610403349054728021467 = 1 := evalModPow (d := 266) (by decide +kernel) (by decide +kernel)
  have factor0 : 2522512421313900716825536885489682816398657256409435781861122280937381761 ^ 1 ∣ p-1 :=
    pocklington_step (n := 92795427326706862163193643806041725736672663017751811620361610403349054728021467) (a := 3) (r := 5857777727213679984637027153093120027266018947015109556174827655789799658006152) (u := 3619019373295407139066641399710424433477313965629846299125650070792171020219481) (v := 228453186649029836065319131937358422007370244916203338419828464377606816366890)
      (by decide +kernel) certPrime107 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 26) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2522512421313900716825536885489682816398657256409435781861122280937381761 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime114 : Nat.Prime 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 := by
  refine prime_of_all_dvd_sub_one (F := 1582770822851832375972918538779859255491569867955292174056742255666164036039139) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4169018347391726478312667431146149278964795032194239586465459101424676070927092127 - 1) % 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 = 1 := evalModPow (d := 272) (by decide +kernel) (by decide +kernel)
  have factor0 : 1582770822851832375972918538779859255491569867955292174056742255666164036039139 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4169018347391726478312667431146149278964795032194239586465459101424676070927092127) (a := 2) (r := 3412812436338047594539080937965619824762051823540516614808543508678529229238573548) (u := 3866828561758746457418010753452480583186798810538840447606033715866428232357471002) (v := 3165435962404372444362321681555980510569899105936544172022369296774492503208761859)
      (by decide +kernel) certPrime111 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1582770822851832375972918538779859255491569867955292174056742255666164036039139 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime115 : Nat.Prime 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 := by
  refine prime_of_all_dvd_sub_one (F := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 - 1) % 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 = 1 := evalModPow (d := 291) (by decide +kernel) (by decide +kernel)
  have factor0 : 293871382506952011533037035969518970427204683596378965535499016882750133696091 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433) (a := 3) (r := 198668085196032217249862218983938345455646333835723341699277048780004894641045136573954) (u := 2801019207092064737517714812268970945751456419919563470183959147177392915510904381132804) (v := 192601889014838660717582765452320561300328306650443245634011631919538682115488588072467)
      (by decide +kernel) certPrime110 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 34) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 293871382506952011533037035969518970427204683596378965535499016882750133696091 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime116 : Nat.Prime 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 := by
  refine prime_of_all_dvd_sub_one (F := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 - 1) % 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 = 1 := evalModPow (d := 355) (by decide +kernel) (by decide +kernel)
  have factor0 : 6569219371254732517358520700675274065542933944782036355798878299758337821064139 ^ 1 ∣ p-1 :=
    pocklington_step (n := 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923) (a := 3) (r := 5465733634504192081504079559566732416310369235433477735619852796780500974361345055556852196144159724770205) (u := 38687452455137935999310954147980999015247977784599059980878813009060808530943905819147639944688173285487200) (v := 3750690981569607856270947896686469048672861561213554597327732015669420328919929116751882433965957941687613)
      (by decide +kernel) certPrime112 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 93) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 6569219371254732517358520700675274065542933944782036355798878299758337821064139 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime118 : Nat.Prime 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 := by
  refine prime_of_all_dvd_sub_one (F := 4169018347391726478312667431146149278964795032194239586465459101424676070927092127) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 - 1) % 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 = 1 := evalModPow (d := 454) (by decide +kernel) (by decide +kernel)
  have factor0 : 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 ^ 1 ∣ p-1 :=
    pocklington_step (n := 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817) (a := 3) (r := 1870332782038426811293124355621312769392908975661560220064429311491230633411037659362808709892045107300096879817915124105344431224700168) (u := 6781275061492639730815388289433164805094968192139769534708548495313097840679839276175942304736123136068827994628150468493568643104847187) (v := 289793484910353555318254867574049190441371345669956614356737092575978594566410867951566032841877580897926299929971324052000575023346884)
      (by decide +kernel) certPrime114 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 183) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime119 : Nat.Prime 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 := by
  refine prime_of_all_dvd_sub_one (F := 4117119743557509665194328719648014246254816124563349631402755300175542248302634052048904569932711464447400061861787183985631766659931679526667) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 - 1) % 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 = 1 := evalModPow (d := 785) (by decide +kernel) (by decide +kernel)
  have factor0 : 92795427326706862163193643806041725736672663017751811620361610403349054728021467 ^ 1 ∣ p-1 :=
    pocklington_step (n := 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819) (a := 2) (r := 56491261167300955508131541611088509982933977681477655445679435902249125301772307661963943007442266596732290744306964655826656591315333588505000568007075957033850825724526607247048790567406505610219758114955120679462259669325623925330695) (u := 95040333400223927825336820739932750504553236603064644747949181501427603798119778801935393201684332448896404942711735208989265359019476615626514712394651662304174656306466061037503797083347346928532409496733801020594119130976748972096780) (v := 52768241436529954093596346623633265803392605941588813871130299880295108780831531834252527592131867142236299656415170869865237411484385741876324943124025628771048336048902877520408321598849621806988955868006789529707094135666647674395501)
      (by decide +kernel) certPrime113 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 519) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 92795427326706862163193643806041725736672663017751811620361610403349054728021467 ∣ p-1 := factor0
  have factor1 : 44367700674110561467213850972770293767462491307345678065875601 ^ 1 ∣ p-1 :=
    pocklington_step (n := 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819) (a := 2) (r := 23174260350401878906393410094908190858837120563648967331757200828144877951534088191529805869358666084039189585903195144421473024448704346583365076099285944510697927883097539929195628044980746716119565487080593256354367410767627144242750) (u := 48134040495252919877112031126433853838142868835662797409680229260582785621404283190345338471532261283604622435352510540406504928253066623201462250116717045882961465940604143249010411300881477199539350896687242045627045729586438333638826) (v := 10963307619866875000007916218306945373321802372989120689592135383849278501218586168909725151660080984934989308833848934490814512201584337027875573368181810562814196928500971147794120932903058256863591347657695743503081212515653150516267)
      (by decide +kernel) certPrime105 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 580) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 92795427326706862163193643806041725736672663017751811620361610403349054728021467 44367700674110561467213850972770293767462491307345678065875601 := coprime_of_bezout (u := 35872451374138204718250795124735904708035674601565555210111489) (v := 75027540394088720168652415683116206559275425121320122219665692159057730886287162) (by decide +kernel)
  have product1 : 4117119743557509665194328719648014246254816124563349631402755300175542248302634052048904569932711464447400061861787183985631766659931679526667 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime120 : Nat.Prime 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 := by
  refine prime_of_all_dvd_sub_one (F := 126451876805119252959661548967232013601866431183534308908427174011662073024932261126233275630388431500884665768427172907593022873289431612806891303891687570778305960728323476541491713906981621716831593952842244282430058291761) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 - 1) % 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 = 1 := evalModPow (d := 1111) (by decide +kernel) (by decide +kernel)
  have factor0 : 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 ^ 1 ∣ p-1 :=
    pocklington_step (n := 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027) (a := 2) (r := 11151576495520225175866499632548209141437907054632446301303425327946656239581216045075592776883434224514527220029767837937505588135455221978326312484856284771981374426513575375625833120423487728038789576782093747126864269335870278898814480780134922840313852403862230365460453346371602760573885692052536377560380217731144678745537721671) (u := 7068177184731031908100198546289291826456079031624178829152442088964652246870977004408745375548763890744972785143759065703354458105194823254627403172643743830103374007036422311433278314054648486897783011829210932332886397008804971405790169357959161547017631998549809261368274637134204271069959998752772337957569247150250894115011399360) (v := 5666938619123237377453006942802281378199906479291381365441033355145014874133339010810454386094559372193491355878304753216447477262285671586841642285092521992377087981173658595131152898935197549972883515837132431233627239348015834510139513714707041986177390319416131158172102594835886091241974401484044912712826902022830800327842087637)
      (by decide +kernel) certPrime118 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 657) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 ∣ p-1 := factor0
  have factor1 : 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 ^ 1 ∣ p-1 :=
    pocklington_step (n := 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027) (a := 2) (r := 7430918623005182418515583027485739340355381694937419033250460074674749466846513029427788630510933488978536458873200777099964256314186141352335102313983482467714794239364801134037995970653246179854382379067630883161019559155418117140365942043254533674086466486981016982783470647104267827156393664716836665227546880402505310865124539698) (u := 1320295827828435410541449555668883820683828669845537772690591792975200283264737736249371157079272136337017513258215050908552188175818279274716365897093224953585425116766434484922810777552364331957108652146111843225608381685920529543223446808766690897501377651109636119903657399877398173709127400792213515317337609259512171031073202200) (v := 705372573338523527098734303233938604427768624610856594196269675670388287175137440423516680498493331115880301874635395846964900355317192346779829844256021441868181885805319109801956974852602897626584979812182881627431874700703754110334298844159159017981457990750394975927384127982334043017860655323713491486014581480554740493360406237)
      (by decide +kernel) certPrime115 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 820) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 := coprime_of_bezout (u := 2660264163979542514006227466875745985522712218641986157647109633295148897633196782936604) (v := 40297930419254076813276201561708055584614541370972611616689380983518492880239453307993341728632117797843806224074943112604868258427520299) (by decide +kernel)
  have product1 : 126451876805119252959661548967232013601866431183534308908427174011662073024932261126233275630388431500884665768427172907593022873289431612806891303891687570778305960728323476541491713906981621716831593952842244282430058291761 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def certPrime121 : Nat.Prime 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 := by
  refine cubicPrime (F := 20444390074939191007840126502819109129308568651949006242183041913679097082356552590915976160922501586342997576410360803400290004476996345839416198629645026028372474471379646911873341282619801524257812853563474802) (S := 19027763696753342491613645119532955159090297323293832766699848681326428338928722994097776482797114201308337077760417805765522699475662280060031515451357249970448432978144040681662237948569203453937954625359531203) (P := 70320666129279363798834439620255268218903612873401537437030044542596585393342710609935915751603363671966850330382216695574632112398761798339737112346041609858764624598357189985955963) (t := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 - 1) % 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 = 1 := evalModPow (d := 2009) (by decide +kernel) (by decide +kernel)
  have factor0 : 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 1441625551620946207457047248965470564389409402762599425351899271770152486754603572858292749407121294799521382886109218432483724841735885920951358771024074388875133195838728359133394904816598365487713957814579248102010938727242778940239768140272732049115017023904043303944787151704207238698653386395562539715004896670726405043813324961545705362881081240218020580890563808812339613362097391705622103753096981189750689463763295609245995676947875873602296241889696917032013083832737239149601214606532040530530249816043864749923789142830956448547370731158089349992504331483805366992267219257895847114418377784) (u := 20894149654554867941497326125550504800888459659703966097970092028120759756736666601015894183302634471538015356937106681711297368168485171009077596285583134356556800906351811431892683723626811323863147144470730381443650366524204592539608657308179498049666878587538194160623750372693796457132489610202256081004802907642174406083068641301950010498353652588746769487977290312887670569498142150752233942093429210608896532194821900913198063176326945603995410979461764852168550337761593364027957812534281022812862715597901282433970777304177816146722385920722086587462654750239068143077128143488422956377801572870) (v := 1024815956867009186935229203120017744836232750260080976914730176703489897481836640192175338003493279570083143387496164835586869427203095560347659558482503197534706283398077393483492060528814199542922667317741122058322458630238962224811625636495151140031031194920514057184085443510999651736600025256498634059321455110315422108197755803665720747396637259310015445845476651759025059372902565803142683335020355397949518735414576957882055238635971861276109970176323052636840712432776018598994798463127403506074330691965009394590772594493042356502338163565067563305831761311163432424658776575469249076569946051)
      (by decide +kernel) certPrime116 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1654) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 ∣ p-1 := factor0
  have factor1 : 20493495920905043950407650450918171260318303154708405513 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 8435892936387385179319295601882251813105136151422319521059317123109426183261715351528212396734815309247116230718475785277411449802991529425966912577832823498923356340632358444596595496884512550087830013484921554078832159027958823524074148566893340105104496429580549858459445737708769513591495662908655896163652580586219213100312254320393270627519767109889378719782650534773687170600683422352282634918296269596348348753120073071116748390371006048132327708496267100787110965866603156572759480030280786823689127865267082759785407102566324695435146972914063018219807828325271000001972757446067937091582982484) (u := 22757483286861533082765019282176132321777413081718744133238300862912288408386542906189767930627806977086918384614556102659731410509770413330993972024646603765004260848424014341330093632434456553067183528544179748887781163357411735686599038273099255112911115265451414001132513769090917704733324632730604303414249700088506752532015212670763268385748636606230947520006959159628003862383425242201522928041514151663128751188696245653396265583956410922043494101143281884688205771264649375197230416382666628929398701063293957518479379920931283822561446085441326279044830017047692068139317738055022356013711269915) (v := 6531666446618682449905741903201152709663969449098548961273846184869403937878327687999651927925404489058282654623046039781340531901977810066986392563175097384099940036736428519671533883302228024434350528168001882583045122914658046597735588950457022139788684107155297076404056552630561123986991545025757445454301187662660290561726827812841315468194273918083216176430716009049659667933462488647519504168552979254329509610667996971585040691459339634568406523150369536242767418963996159893433515525487959379858072985861914814122728888247359572171316319399284653954241223408041841617438562619990583486559697216)
      (by decide +kernel) certPrime104 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1825) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 20493495920905043950407650450918171260318303154708405513 := coprime_of_bezout (u := 1074359182072737949807042753) (v := 2955566679549013542297149911198397867886749769743320614609755429233124809255386) (by decide +kernel)
  have product1 : 1155376051142904261753892129723354230062378263993303232441221485043851055318416425942907969362355972577059823664520523378614464310612642696580239797827048176610499 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  have factor2 : 4340301546362831119363 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 17634439250482862941618659688439874220070103199513121254120781701904362095350875268997577054658529471582439405654112076360244020771209297087665815634057374727552989736563816433621309427125128260367394540621105354201108400246397906769471711980990196894803550981482943557673006551698126887012141781076510014981182456734382591167988305339440467743744618428843398412734389589309861857469190102355344029545280802780755046287427298236756075793914883422397320276668143799489089979810527818210419977714968983668814007229378570852706125106251239123647974890084877259321397885100239407688813376462139560936851396348) (u := 2955746628310978633977961578222175826613091866082665483031425851273666951906802745874299914960352158343044519182952331627535796629012638831611894922744119259192735677538699187222497883019053594695267884513812085947822077424497792417655014913635946275187428761379108692210640421500524147950624157974164000901721894618696614843786930151957579824822625928665044900862669417622270875758406688624329408078930723544823278969479522871487152375194987361796855238979407379950436445832520890643309353317072463586697691259338526381408966376925219027299947746685241037867243511383923125966887503183829808401083045242) (v := 1773362676994674362372229687254741970355443477195241456577889813513085047379442606828089701506334801988816891293304983893533574643733171141469549281376125806641769178432977168709514181470373592978523074956641204588005567407311470393548431035464717566210587401736432344090184291710133398835241676434808887780719983100097849665809094292274721869444845772067312613601855489161561697423933374512582398461710759714769848439599045474903904208269248345139087118035885350283132091509109309162019190300878821667495366781659320965930215875888464232109360612500572532942980816825932530226733462334711054848666753247)
      (by decide +kernel) certPrime90 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1937) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop2 : Nat.Coprime 1155376051142904261753892129723354230062378263993303232441221485043851055318416425942907969362355972577059823664520523378614464310612642696580239797827048176610499 4340301546362831119363 := coprime_of_bezout (u := 623835163204443913852) (v := 166063163982520843637811695260930125629854005873366075783522876660135357695289547705571499826222319194993646861373185586280286820036746411063136923468409231234769) (by decide +kernel)
  have product2 : 5014680461406128820141789370922414748094860674463423884250041895826777179713719977333227833372585353233583283670608960564542880871463174044955022977459239819551578554529169467427992137 ∣ p-1 := cop2.mul_dvd_of_dvd_of_dvd product1 factor2
  have factor3 : 219256122131 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 6217680253633683185046488846187729112322229654351786987569528560018523323624800710154870783760065139566607189592064344347110784115154189281317105181488221737694999594778812229339821602130801220882511096436670599746385719425907478711105365755575347856509669868736577406022704922429385596033750133946963929507614317488225021502689189378342664841689967962545925516043380166229889699378780552243690508776380368097860570063569362065070321517279448253529846644126083046538402665649444985053318056586060815473303480744096227439305495736489121044336369794449683100245414700979871837336849617279588913177849278273) (u := 5347930048711328732858544336294954891441051379581518921011513220298037090308656584501050827493194456106856545949382362681451038191714373563197799689397440681576753435356238252522631211388748865108193825636254789949104127634847283638010375481030098630420662466296902351265303043766875781054980797977483456677379338568332838530013116142351813651108025664752066245939543951503469740293777611507519586648369510662349169735289635652800894394865765178390485559668176977121502580192664092011595837481735751778067008955974376681209099316077620417908668329097391419515444167368593243175765107492605238289261991765) (v := 1131313082381154384704292503053364277465739531004603093299921052702176876130761644977565850877000095293113321590943088736713383246945651449159128265906629137258593627464769265763495919286004649702462767184085497608018337649738910037763133772197656427586462746455677106621455618959121206059601048110843313514603865895884421309767397204242799814306667696943908524173244000970360059624236161069463624122931111844391331813027792861212244026541352385804800320418986541605361677575747332332697219031639638476142247514572418451737161410584581494351043169924559646248330980302772224857823585891237821006687784981)
      (by decide +kernel) certPrime73 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1971) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop3 : Nat.Coprime 5014680461406128820141789370922414748094860674463423884250041895826777179713719977333227833372585353233583283670608960564542880871463174044955022977459239819551578554529169467427992137 219256122131 := coprime_of_bezout (u := 144295919526) (v := 3300240473446537611446363809521310715480956440379580381078004081186524773636511879111822160963447169874453211972797957708105658310617268297632755517107287012063885458715900508355351031) (by decide +kernel)
  have product3 : 1099499391694001612580927103047842628133722371613581500057549593253262636535435122966508753518388091835804312215243056232682376596540113401069567802347714345950019309205688023952388070438179683947 ∣ p-1 := cop3.mul_dvd_of_dvd_of_dvd product2 factor3
  have factor4 : 73215361 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 27669607196603404761161220830627702999434913457789490242259036833898899249665127280433174248159264865102606612222099902891735566560930812117463617618578415152976965267250289065588930231494968095157695184027390815846080182026834171971519998582248055783218677755205626475598662905289128366042679604228012526605516007239110354387481211705679241845134868068398859825189326307578019743911164967906757337276404329877845474621504386443927314768298998058347230197004104581466338523973129435816123238116530592502144469978164593838444658667064531405310763737837124014393178149465334162396411282905969685270223637804) (u := 25170812133607069553204325832702403854942695413433904916540724466231686874759881874095201462006496395003044403779706695876213099727816551195281222972525111910175389498375713340374409120020156912363119815356353896720895905536044659754329819241331581647383210185737542322050968110569011799147972931747911609728052577052807998118685520494374356572779854660285063102538936205527362746353749813395603568940048534258008412515162415392263911113867269800500192604461981450707948432462519710133593994147671768939316992014108206157590452834391608899178584020624101463993974958590295723011717703907720889150703758799) (v := 23695666499436272026969160156666336028733373025106627428505488126625606143199803275909954739882810583200256123443684333147181629884371870565026983345647879964223908504397463684798896987764068380992091246935735697621262029444652787488097591263175522039686036321507621028988504001979082346706407892201193100640752674385995771977670530301066207337000961724924262571937033369881535174920029413279913877172480754532496618167751362894642562758816916314789399052768387983219545123985835089163736134720502719074709128023122931379068318131757550859469436781838694153874415258781684554284553349308768185985318020844)
      (by decide +kernel) certPrime62 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1982) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop4 : Nat.Coprime 1099499391694001612580927103047842628133722371613581500057549593253262636535435122966508753518388091835804312215243056232682376596540113401069567802347714345950019309205688023952388070438179683947 73215361 := coprime_of_bezout (u := 57842221) (v := 868635842739749731607037570700267214003514740185695563637804043490481818337620608246280106703907825732565721282274199635869328704154051425215639887343870530711601242222144354905350043251835582926) (by decide +kernel)
  have product4 : 80500244882156729599694719564331998289999239711464522029635014245440788361753671820072329298508804281859565444195730064819140200853635753640246192762864553363609551680465071927050739389224753743045509867 ∣ p-1 := cop4.mul_dvd_of_dvd_of_dvd product3 factor4
  have factor5 : 247531 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 8989751889918580198826813035728684300868329612776968802871439572003205339087059025955955167148998377674842093649859477785717369864938525692167832943019979120041367612930386632272877366510863346830297970670900156772559305927017778667164185443637363025800977853509683788000132232937633292173042924157947116825442241383364768966466466584745445071994564284921331597499475251664874951472825540644114049611078918056862405525358138606871759595495896093623384108475840054598261140886306941635441130108951916165259321333990287278715890840848752646690657122763087138198143564888777654830324884326896223446412853135) (u := 3543910548179129768668738585809776893984740984737455126992352890933816268618881419011709686506727994647787314208858450445029949228309498149509579871018557428540281665215919702240378849749664425588084026118272922500379740481499751624784933772836725933882855692278071860849879412822537826869367555051424341415626490132247976949128235748365163475944129681707487980530115796640000204676449406612131848273192913329036436419054925866189272619255657892440530516150803224411757820904444089651943652015618369500057879912651463348854793189457123120319495406157563068571596673103891367756283649650447478747081352084) (v := 1083924826926279640807944065684631359849148664253183355186994445008093170260145935948624445915170941440108668377474535520146533282746058446277973903019632142217768287277982699022546885486768941740760665852882435858168198589790462784271439300066792096859100312034222314157657919392948208247457541018734168286024373172907680746811112796461582725640643607326641712087572430544544938667003434563795606967333339838873584314747086947436035751876568980561567844092108915618457083070957982630207793128232020664324314190663454086418833140593437262227906576827200095982195230059982725595196167759594920570049924445)
      (by decide +kernel) certPrime42 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1991) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop5 : Nat.Coprime 80500244882156729599694719564331998289999239711464522029635014245440788361753671820072329298508804281859565444195730064819140200853635753640246192762864553363609551680465071927050739389224753743045509867 247531 := coprime_of_bezout (u := 11368) (v := 3697018893877363651782320485140552724954496030961490425170547696822502563704811685205417662698603759028887452357955405088106078847918568774748692969075567272937585124705701256273811382722596363893578405) (by decide +kernel)
  have product5 : 19926306115925137434542033628478663868721801805018524602517584711188203783973248139294323743589182832692980093967213258674746593057501311734323780340784625758647635937017199719174796571754192518769798102888377 ∣ p-1 := cop5.mul_dvd_of_dvd_of_dvd product4 factor5
  have factor6 : 3 ^ 3 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202497491365045448625012843100649255268154626934714949366316847707378478222727046036444549475137033395952237097577337268512772850252862011337719579576636258941036289288836002451594652415649991554593690959231470102917061332098505471546829652789586683833659452883926194167982591226046357086464963301731205121) (u := 24493454832517429850300441625123882325809444311225497610189711718949680243037233362275402374752133758260180578965065872500205204498411847070419868931555267955014397684333286400146939551624542905904837757880210398886744632244562850975427632221966155513793065932407978412574854315866306485234381700687004333926985558883813039819842265025736614202994397800987719079574436719872725066507006494199172233663887476976962370617679984693667147455809841719202255608765256768565790525115091157886430983862592865532300232248461506197891120832858996070019115039396065560616853308287986885587383703800964334126907785218) (v := 12246727416258714925150220812561941162904722155612748805094855859474840121518616681137701187376066879130090289482532936250102602249205923535209934465777633977507198842166643200073469775812271452952418878940105199443372316122281425487713816110983077756896532966203989206287427157933153242617190850343502095529585633690751790014917861846080936341176418531586696623094660336532954204178670367207665070441401898843620015099051646537147860906968680962417296480550602153831063101017642771779181742790350579738269095814397529219337111091312436931383250339278602305665242077196209039928147501071236585692333430101)
      (by decide +kernel) certPrime1 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2007) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop6 : Nat.Coprime 19926306115925137434542033628478663868721801805018524602517584711188203783973248139294323743589182832692980093967213258674746593057501311734323780340784625758647635937017199719174796571754192518769798102888377 27 := coprime_of_bezout (u := 4) (v := 2952045350507427768080301278293135387958785452595336978150753290546400560588629353969529443494693752991552606513661223507369865638148342479159078569005129742021871990669214773211080973593213706484414533761241) (by decide +kernel)
  have product6 : 538010265129978710732634907968923924455488648735500164267974787202081502167277699760946741076907936482710462537114757984218158012552535416826742069201184895483486170299464392417719507437363198006784548777986179 ∣ p-1 := cop6.mul_dvd_of_dvd_of_dvd product5 factor6
  have factor7 : 19 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 13220594280759395902582527113687078220003989995821286510457923358722782529041733194329531760363735240257695322970134344071044039083002406994096095565862802801726857654889487825493102126653986362521705360865827985748463249626655545258521397519066373420674714560650677766231760966202963880018221039081717774599435830717754536101528950386358977096009874540035250958374308436005178279727773432031274534571486916610174673801349716133780582287046999557098904901356557406168923276752444989788473595746697343185161498022805981587760866073528500258923658836774095413904901484609037602951702810459970614652436230602) (u := 19330826068479991663206955143723850532183056699797988857406300245958492820983104565503648235680742529397556765389052128636878647609383477623053815865438946412880628210846920909397041685179407813775599896855331054060721237504029193585853760653972524818267021720671726528464612720799059032965546974783633062238712320124181812720869387712521798417314696845361117356798998422714070062368555649485793668538359858629944532177271236353327426116882603976807493769340487878399099087736874911260094883922198100530440950278955725997549879384203203697910951259237280386262279242309342184049419849721374898643138551128) (v := 8695010235415148326811817898461936758098235287356222018749670733413916954107129434380779994537969671148665931046740819073069803829472963052203828967347875442272931575632130715953744810416938412911249334887128146167620304998526354649065640012745398708460208934563390218211898553539071465972064628489655677701312946208903951421443661282305917352926556281155327915012667555429344393160526801751439330427498879139860756971965198447897476862170272633713882038627185313066811758289125479032696642764286577614529389278249197018373187274830464479234633836410130173728639646147145731472461943120423014451406293853)
      (by decide +kernel) certPrime3 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2004) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop7 : Nat.Coprime 538010265129978710732634907968923924455488648735500164267974787202081502167277699760946741076907936482710462537114757984218158012552535416826742069201184895483486170299464392417719507437363198006784548777986179 19 := coprime_of_bezout (u := 12) (v := 339795956924197080462716783980373004919255988675052735327141970864472527684596441954282152259099749357501344760283005042664099797401601315890573938442853618200096528610188037316454425749913598741127083438728113) (by decide +kernel)
  have product7 : 10222195037469595503920063251409554564654284325974503121091520956839548541178276295457988080461250793171498788205180401700145002238498172919708099314822513014186237235689823455936670641309900762128906426781737401 ∣ p-1 := cop7.mul_dvd_of_dvd_of_dvd product6 factor7
  have factor8 : 2 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520258) (u := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202583212053620350010688717104574055412999539319651392054912347738448106306817040926244005345442289064602444671410741520258787821875717396461207456197233847539467765831034596299478021012490490523728714592688694474716929987628644661687302977141155300336976022455747686505323874664699578081559660947075760129) (v := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202583212053620350010688717104574055412999539319651392054912347738448106306817040926244005345442289064602444671410741520258787821875717396461207456197233847539467765831034596299478021012490490523728714592688694474716929987628644661687302977141155300336976022455747686505323874664699578081559660947075760128)
      (by decide +kernel) certPrime0 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2008) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop8 : Nat.Coprime 10222195037469595503920063251409554564654284325974503121091520956839548541178276295457988080461250793171498788205180401700145002238498172919708099314822513014186237235689823455936670641309900762128906426781737401 2 := coprime_of_bezout (u := 1) (v := 5111097518734797751960031625704777282327142162987251560545760478419774270589138147728994040230625396585749394102590200850072501119249086459854049657411256507093118617844911727968335320654950381064453213390868700) (by decide +kernel)
  have product8 : 20444390074939191007840126502819109129308568651949006242183041913679097082356552590915976160922501586342997576410360803400290004476996345839416198629645026028372474471379646911873341282619801524257812853563474802 ∣ p-1 := cop8.mul_dvd_of_dvd_of_dvd product7 factor8
  exact product8


-- Write n = 1 + F*S + F^2*P. If n factors as (1+F*a)(1+F*b), a ≤ b,
-- there is a carry k with a+b = S+F*k and a*b+k = P. The ordinary cubic
-- test handles k=0. Otherwise F ≤ 2*b bounds a and k by B.
-- Choose a continued-fraction multiplier m with m*S mod F small. Then
-- m*P + m*a^2 ≡ a*(m*S mod F) + m*k modulo F, yet the left residue
-- is strictly larger than the right. This works even when F^3 < n.
set_option maxHeartbeats 1000000 in
private lemma carryPrime {n F S P t B m : ℕ} (hn : 2 ≤ n) (hF : 1 < F)
    (hs : S < F) (hP : 2*P+2 < B*F)
    (hlo : B*(m*S % F) + m*B < m*P % F)
    (hhi : m*P % F + m*B^2 < F) (ht : 0 < t)
    (hnval : n = (F * P + S) * F + 1)
    (hforbid : ∀ a b : Fin t, (a.val + b.val) % t = S % t →
      (a.val * b.val) % t = P % t → False)
    (hall : ∀ p, p.Prime → p ∣ n → F ∣ p - 1) : n.Prime := by
  have residue (x : ℕ) : x ∣ n → x ≡ 1 [MOD F] := by
    induction x using Nat.recOnMul with
    | zero => intro h; simp at h; omega
    | one => intro _; rfl
    | prime p hp =>
      intro h
      rcases hall p hp h with ⟨k, hk⟩
      have hpe : p = F*k + 1 := by have := hp.one_lt; omega
      rw [hpe]
      simp [Nat.ModEq]
    | mul x y hx hy =>
      intro h
      exact one_mul (1 : ℕ) ▸ (hx (dvd_trans (dvd_mul_right x y) h)).mul
        (hy (dvd_trans (dvd_mul_left y x) h))
  by_contra hnot
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨q, hpq⟩ := hpd
  have hp1 := hp.one_lt
  have hq1 : 1 < q := by
    by_contra! hq
    interval_cases q <;> simp_all
  have hq : q ∣ n := ⟨p, by rwa [mul_comm]⟩
  obtain ⟨a, ha⟩ := hall p hp ⟨q,hpq⟩
  have hpr : p = F*a+1 := by omega
  have hqrmod : q % F = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hF] using residue q hq
  let b := q / F
  have hqr : q = F*b+1 := by dsimp [b]; have := Nat.div_add_mod q F; omega
  have ha0 : a ≠ 0 := by rintro rfl; simp_all
  have hb0 : b ≠ 0 := by intro h; simp [h] at hqr; omega
  have hx : F*(a*b)+(a+b) = F*P+S := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < F)
    nlinarith only [hnval,hpq,hpr,hqr,show n = (F*a+1)*(F*b+1) by rw [← hpr,← hqr,hpq]]
  have hprod : a*b ≤ P := by
    by_contra! he
    have := Nat.mul_le_mul_left F he
    nlinarith
  have hab : a+b ≤ a*b+1 := by
    obtain ⟨a',rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    obtain ⟨b',hbb⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [hbb]
    nlinarith
  let k := P - a*b
  have hPk : P = a*b + k := by unfold k; omega
  have hsum : a+b = S + F*k := by
    calc
      a+b = F*P+S - F*(a*b) := by rw [← hx, Nat.add_sub_cancel_left]
      _ = S + F*k := by rw [hPk, Nat.mul_add]; omega
  by_cases hcarry : k = 0
  · rw [hcarry, mul_zero, add_zero] at hsum
    have hPR : a*b = P := by omega
    apply hforbid ⟨a%t,Nat.mod_lt _ ht⟩ ⟨b%t,Nat.mod_lt _ ht⟩
    · dsimp; rw [← Nat.add_mod, hsum]
    · dsimp; rw [← Nat.mul_mod, hPR]
  have hkle : k ≤ B := by
    have hk : F*k ≤ P+1 := by omega
    by_contra! h
    have := Nat.mul_le_mul_left F (Nat.le_of_lt h)
    rw [mul_comm F B] at this
    omega
  have hpqle : p ≤ q := by
    have hmin : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
    rw [hpq, sq] at hmin
    exact Nat.le_of_mul_le_mul_left hmin hp.pos
  have hab' : a ≤ b := Nat.le_of_mul_le_mul_left (by omega : F*a ≤ F*b) (by omega)
  have hsmall : a ≤ B := by
    have hf : F ≤ F*k := Nat.le_mul_of_pos_right F (by omega)
    have hfb : F ≤ 2*b := by omega
    have haF : a*F ≤ 2*P := by
      calc
        a*F ≤ a*(2*b) := Nat.mul_le_mul_left a hfb
        _ = 2*(a*b) := by ring
        _ ≤ 2*P := Nat.mul_le_mul_left 2 hprod
    by_contra! h
    have := Nat.mul_le_mul_right F (Nat.le_of_lt h)
    omega
  have heq : m*P + m*a^2 = a*(m*S) + m*k + F*(a*m*k) := by
    rw [hPk]
    linear_combination a*m*hsum
  have heqmod : m*P%F + m*a^2 ≡ a*(m*S%F) + m*k [MOD F] := by
    calc
      _ ≡ m*P + m*a^2 [MOD F] := (Nat.mod_modEq _ _).add_right _
      _ ≡ a*(m*S) + m*k [MOD F] := by rw [heq]; simp [Nat.ModEq]
      _ ≡ a*(m*S%F) + m*k [MOD F] := ((Nat.mod_modEq _ _).symm.mul_left _).add_right _
  have hright : a*(m*S%F) + m*k < m*P%F :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hsmall)
      (Nat.mul_le_mul_left m hkle)) hlo
  have hleft : m*P%F + m*a^2 < F :=
    lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hsmall 2)) _) hhi
  rw [Nat.ModEq, Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt
    (show a*(m*S%F) + m*k < F by omega)] at heqmod
  omega

private def extra0 : Nat.Prime 283 := by norm_num
private def extra1 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra2 : Nat.Prime 10310257 := by
  refine prime_of_all_dvd_sub_one (F := 6509) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (10310257 - 1) % 10310257 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 283 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 778493) (u := 2998137) (v := 226379)
      (by decide +kernel) extra0 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 16) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 283 ∣ p-1 := factor0
  have factor1 : 23 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 6565414) (u := 2060367) (v := 1312010)
      (by decide +kernel) extra1 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 283 23 := coprime_of_bezout (u := 10) (v := 123) (by decide +kernel)
  have product1 : 6509 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra3 : Nat.Prime 4515892567 := by
  refine prime_of_all_dvd_sub_one (F := 10310257) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (4515892567 - 1) % 4515892567 = 1 := evalModPow (d := 33) (by decide +kernel) (by decide +kernel)
  have factor0 : 10310257 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 366622151) (u := 2982564949) (v := 242139147)
      (by decide +kernel) extra2 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 10310257 ∣ p-1 := factor0
  exact product0
private def extra4 : Nat.Prime 127 := by norm_num
private def extra5 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra6 : Nat.Prime 202693 := by
  refine prime_of_all_dvd_sub_one (F := 2413) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (202693 - 1) % 202693 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 127 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 132965) (u := 132434) (v := 86875)
      (by decide +kernel) extra4 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 11) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 127 ∣ p-1 := factor0
  have factor1 : 19 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 29360) (u := 115075) (v := 16668)
      (by decide +kernel) extra5 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 127 19 := coprime_of_bezout (u := 3) (v := 20) (by decide +kernel)
  have product1 : 2413 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra7 : Nat.Prime 214281050008614147101 := by
  refine prime_of_all_dvd_sub_one (F := 915339812082931) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (214281050008614147101 - 1) % 214281050008614147101 = 1 := evalModPow (d := 68) (by decide +kernel) (by decide +kernel)
  have factor0 : 4515892567 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 208719685260684184109) (u := 22648634327045153697) (v := 22060820721828444775)
      (by decide +kernel) extra3 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 36) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4515892567 ∣ p-1 := factor0
  have factor1 : 202693 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 172586575643042986447) (u := 170496038319560742440) (v := 137321183618874001339)
      (by decide +kernel) extra6 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 50) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 4515892567 202693 := coprime_of_bezout (u := 172983) (v := 3853969520) (by decide +kernel)
  have product1 : 915339812082931 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1
private def extra8 : Nat.Prime 29033 := by norm_num
private def extra9 : Nat.Prime 8329 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra10 : Nat.Prime 13960480169367449 := by
  refine prime_of_all_dvd_sub_one (F := 241815857) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (13960480169367449 - 1) % 13960480169367449 = 1 := evalModPow (d := 54) (by decide +kernel) (by decide +kernel)
  have factor0 : 29033 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 3126607763537894) (u := 3610066913982706) (v := 808515402279393)
      (by decide +kernel) extra8 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 39) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 29033 ∣ p-1 := factor0
  have factor1 : 8329 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 8663506480197732) (u := 8785209773724604) (v := 5451869912867627)
      (by decide +kernel) extra9 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 41) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 29033 8329 := coprime_of_bezout (u := 492) (v := 1715) (by decide +kernel)
  have product1 : 241815857 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra11 : Nat.Prime 73354899857220828164098136719152965303952152137469 := by
  refine prime_of_all_dvd_sub_one (F := 2991466349316492437320974599807115349) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (73354899857220828164098136719152965303952152137469 - 1) % 73354899857220828164098136719152965303952152137469 = 1 := evalModPow (d := 166) (by decide +kernel) (by decide +kernel)
  have factor0 : 214281050008614147101 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 53683604453786155275349967218543759556700444968026) (u := 69702149936377053799870780509772271655485056262629) (v := 51010398133542326217611751682035165202170769000396)
      (by decide +kernel) extra7 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 99) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 214281050008614147101 ∣ p-1 := factor0
  have factor1 : 13960480169367449 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 3233075215213704662392515541207131299617281502098) (u := 14222165210262432038619329658331543379342116289803) (v := 626833789392022687135895709566259446039209343810)
      (by decide +kernel) extra10 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 113) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 214281050008614147101 13960480169367449 := coprime_of_bezout (u := 10086801755512360) (v := 154823505006837794591) (by decide +kernel)
  have product1 : 2991466349316492437320974599807115349 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra12 : Nat.Prime 29488669742602772921967450961099492052188765159262539 := by
  refine prime_of_all_dvd_sub_one (F := 73354899857220828164098136719152965303952152137469) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (29488669742602772921967450961099492052188765159262539 - 1) % 29488669742602772921967450961099492052188765159262539 = 1 := evalModPow (d := 175) (by decide +kernel) (by decide +kernel)
  have factor0 : 73354899857220828164098136719152965303952152137469 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 8443740087572136716327209602909974516624542301082585) (u := 24486716759332034219138512784339239042118038224794434) (v := 7011488606252303116358801441336745607630366926428845)
      (by decide +kernel) extra11 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 73354899857220828164098136719152965303952152137469 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra13 : Nat.Prime 353864036911233275063609411533193904626265181911150469 := by
  refine prime_of_all_dvd_sub_one (F := 29488669742602772921967450961099492052188765159262539) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (353864036911233275063609411533193904626265181911150469 - 1) % 353864036911233275063609411533193904626265181911150469 = 1 := evalModPow (d := 178) (by decide +kernel) (by decide +kernel)
  have factor0 : 29488669742602772921967450961099492052188765159262539 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 4096) (u := 335371508486568092923533119941471439280716769474279602) (v := 3881)
      (by decide +kernel) extra12 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 29488669742602772921967450961099492052188765159262539 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra14 : Nat.Prime 5170348648719784216042306101391349522592526996639649319669912011462199941 := by
  refine prime_of_all_dvd_sub_one (F := 353864036911233275063609411533193904626265181911150469) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (5170348648719784216042306101391349522592526996639649319669912011462199941 - 1) % 5170348648719784216042306101391349522592526996639649319669912011462199941 = 1 := evalModPow (d := 242) (by decide +kernel) (by decide +kernel)
  have factor0 : 353864036911233275063609411533193904626265181911150469 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 3371277948903587192886025898796217500240915106627588433111520500833661597) (u := 4053303121770213836648787947838637980278119832285276544926951153425326144) (v := 2642918759072369274659528988560357983317984534708638386191001987992526003)
      (by decide +kernel) extra13 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 64) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 353864036911233275063609411533193904626265181911150469 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra15 : Nat.Prime 3958859429037736877470306072068655902413162916380964479057367144710444905514865617548944617905483 := by
  refine prime_of_all_dvd_sub_one (F := 5170348648719784216042306101391349522592526996639649319669912011462199941) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (3958859429037736877470306072068655902413162916380964479057367144710444905514865617548944617905483 - 1) % 3958859429037736877470306072068655902413162916380964479057367144710444905514865617548944617905483 = 1 := evalModPow (d := 321) (by decide +kernel) (by decide +kernel)
  have factor0 : 5170348648719784216042306101391349522592526996639649319669912011462199941 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 2351602901327695132739536141276211535216973269225811425811200596300730748782478130256093076318005) (u := 3354117951123636268225811782525973052542540074838014242748118927922551278647999955286272083562164) (v := 1992380292011237556445269122884885419433214933611860628966737428420098034901723827855366394686285)
      (by decide +kernel) extra14 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 80) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 5170348648719784216042306101391349522592526996639649319669912011462199941 ∣ p-1 := factor0
  exact product0
private def extra16 : Nat.Prime 6007 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra17 : Nat.Prime 13984297 := by
  refine prime_of_all_dvd_sub_one (F := 6007) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (13984297 - 1) % 13984297 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 6007 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 8978936) (u := 10805431) (v := 6937872)
      (by decide +kernel) extra16 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 6007 ∣ p-1 := factor0
  exact product0
private def extra18 : Nat.Prime 1123 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra19 : Nat.Prime 528016700740554929 := by
  refine prime_of_all_dvd_sub_one (F := 15704365531) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (528016700740554929 - 1) % 528016700740554929 = 1 := evalModPow (d := 59) (by decide +kernel) (by decide +kernel)
  have factor0 : 13984297 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 308426651611136238) (u := 8557860505179932) (v := 4998842379163227)
      (by decide +kernel) extra17 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 36) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 13984297 ∣ p-1 := factor0
  have factor1 : 1123 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 475261843596481312) (u := 98939904074179793) (v := 89054685485523118)
      (by decide +kernel) extra18 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 49) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 13984297 1123 := coprime_of_bezout (u := 801) (v := 9974552) (by decide +kernel)
  have product1 : 15704365531 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra20 : Nat.Prime 7357119351270789668217444636456059 := by
  refine prime_of_all_dvd_sub_one (F := 528016700740554929) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (7357119351270789668217444636456059 - 1) % 7357119351270789668217444636456059 = 1 := evalModPow (d := 113) (by decide +kernel) (by decide +kernel)
  have factor0 : 528016700740554929 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 4486291390440298127325849668106225) (u := 4243107792674708610077840728204248) (v := 2587400998965531294022922918851789)
      (by decide +kernel) extra19 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 54) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 528016700740554929 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra21 : Nat.Prime 5496307170451271548550041724892688009120029972254637091 := by
  refine prime_of_all_dvd_sub_one (F := 7357119351270789668217444636456059) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (5496307170451271548550041724892688009120029972254637091 - 1) % 5496307170451271548550041724892688009120029972254637091 = 1 := evalModPow (d := 182) (by decide +kernel) (by decide +kernel)
  have factor0 : 7357119351270789668217444636456059 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 5173628536037558066048228715156926271665656250576350613) (u := 487172635070198142832058688479856957548726048927332201) (v := 458571576990091773066905468601817387900728123316259121)
      (by decide +kernel) extra20 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 70) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 7357119351270789668217444636456059 ∣ p-1 := factor0
  exact product0
private def extra22 : Nat.Prime 1553 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra23 : Nat.Prime 217421 := by
  refine prime_of_all_dvd_sub_one (F := 1553) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (217421 - 1) % 217421 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 1553 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 80) (u := 16513) (v := 6)
      (by decide +kernel) extra22 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1553 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra24 : Nat.Prime 22176943 := by
  refine prime_of_all_dvd_sub_one (F := 217421) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (22176943 - 1) % 22176943 = 1 := evalModPow (d := 25) (by decide +kernel) (by decide +kernel)
  have factor0 : 217421 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 14447261) (u := 22001540) (v := 14332993)
      (by decide +kernel) extra23 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 7) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 217421 ∣ p-1 := factor0
  exact product0
private def extra25 : Nat.Prime 38561 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra26 : Nat.Prime 521336009647589537 := by
  refine prime_of_all_dvd_sub_one (F := 855165099023) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (521336009647589537 - 1) % 521336009647589537 = 1 := evalModPow (d := 59) (by decide +kernel) (by decide +kernel)
  have factor0 : 22176943 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 468619420439017004) (u := 383537164386934982) (v := 344754554386765985)
      (by decide +kernel) extra24 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 35) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 22176943 ∣ p-1 := factor0
  have factor1 : 38561 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 300454056809671378) (u := 488388059776341080) (v := 281465640473209207)
      (by decide +kernel) extra25 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 44) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 22176943 38561 := coprime_of_bezout (u := 26546) (v := 15266957) (by decide +kernel)
  have product1 : 855165099023 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra27 : Nat.Prime 608155799603643564302397815759177 := by
  refine prime_of_all_dvd_sub_one (F := 521336009647589537) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (608155799603643564302397815759177 - 1) % 608155799603643564302397815759177 = 1 := evalModPow (d := 109) (by decide +kernel) (by decide +kernel)
  have factor0 : 521336009647589537 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 566202219937416274725398317161876) (u := 25425303337266234614914983336573) (v := 23671340800374885578239393050262)
      (by decide +kernel) extra26 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 51) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 521336009647589537 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra28 : Nat.Prime 52210106066211645179994522009574348903823 := by
  refine prime_of_all_dvd_sub_one (F := 608155799603643564302397815759177) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (52210106066211645179994522009574348903823 - 1) % 52210106066211645179994522009574348903823 = 1 := evalModPow (d := 136) (by decide +kernel) (by decide +kernel)
  have factor0 : 608155799603643564302397815759177 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 25118165980517598500082219987155868470279) (u := 46932856372564494932274279618957881455856) (v := 22579292882700830932275540070795703807729)
      (by decide +kernel) extra27 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 27) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 608155799603643564302397815759177 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra29 : Nat.Prime 23365041083799063007245010292408927930007906086731 := by
  refine prime_of_all_dvd_sub_one (F := 52210106066211645179994522009574348903823) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (23365041083799063007245010292408927930007906086731 - 1) % 23365041083799063007245010292408927930007906086731 = 1 := evalModPow (d := 164) (by decide +kernel) (by decide +kernel)
  have factor0 : 52210106066211645179994522009574348903823 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 16639211400185908487797076482647911883328556961646) (u := 9701510674764020464232593670183607361559908002561) (v := 6908846701343425623088368006507522074644928912324)
      (by decide +kernel) extra28 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 29) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 52210106066211645179994522009574348903823 ∣ p-1 := factor0
  exact product0
private def extra30 : Nat.Prime 28099 := by norm_num
private def extra31 : Nat.Prime 641 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra32 : Nat.Prime 7564812781 := by
  refine prime_of_all_dvd_sub_one (F := 18011459) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (7564812781 - 1) % 7564812781 = 1 := evalModPow (d := 33) (by decide +kernel) (by decide +kernel)
  have factor0 : 28099 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 537847057) (u := 1604997426) (v := 114112955)
      (by decide +kernel) extra30 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 28099 ∣ p-1 := factor0
  have factor1 : 641 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 5128530944) (u := 3950843576) (v := 2678456707)
      (by decide +kernel) extra31 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 24) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 28099 641 := coprime_of_bezout (u := 525) (v := 23014) (by decide +kernel)
  have product1 : 18011459 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra33 : Nat.Prime 8924125048009182859 := by
  refine prime_of_all_dvd_sub_one (F := 7564812781) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (8924125048009182859 - 1) % 8924125048009182859 = 1 := evalModPow (d := 63) (by decide +kernel) (by decide +kernel)
  have factor0 : 7564812781 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 1218289741117293455) (u := 5262870598888139100) (v := 718468334426083061)
      (by decide +kernel) extra32 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 31) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 7564812781 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra34 : Nat.Prime 117445735812304244902564460078011 := by
  refine prime_of_all_dvd_sub_one (F := 8924125048009182859) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (117445735812304244902564460078011 - 1) % 117445735812304244902564460078011 = 1 := evalModPow (d := 107) (by decide +kernel) (by decide +kernel)
  have factor0 : 8924125048009182859 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 38588692649304594690955968975684) (u := 104567018069781840620929975156081) (v := 34357182009551955645785255729302)
      (by decide +kernel) extra33 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 44) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 8924125048009182859 ∣ p-1 := factor0
  exact product0
private def extra35 : Nat.Prime 233 := by norm_num
private def extra36 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra37 : Nat.Prime 3669751 := by
  refine prime_of_all_dvd_sub_one (F := 29125) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (3669751 - 1) % 3669751 = 1 := evalModPow (d := 22) (by decide +kernel) (by decide +kernel)
  have factor0 : 233 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 1647087) (u := 2098402) (v := 941821)
      (by decide +kernel) extra35 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 233 ∣ p-1 := factor0
  have factor1 : 5 ^ 3 ∣ p-1 :=
    pocklington_step (a := 2) (r := 230577) (u := 2075535) (v := 130409)
      (by decide +kernel) extra36 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 233 125 := coprime_of_bezout (u := 22) (v := 41) (by decide +kernel)
  have product1 : 29125 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra38 : Nat.Prime 8667951863 := by
  refine prime_of_all_dvd_sub_one (F := 3669751) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (8667951863 - 1) % 8667951863 = 1 := evalModPow (d := 34) (by decide +kernel) (by decide +kernel)
  have factor0 : 3669751 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 3731055650) (u := 671248605) (v := 288933988)
      (by decide +kernel) extra37 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3669751 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra39 : Nat.Prime 1213513260821 := by
  refine prime_of_all_dvd_sub_one (F := 8667951863) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (1213513260821 - 1) % 1213513260821 = 1 := evalModPow (d := 41) (by decide +kernel) (by decide +kernel)
  have factor0 : 8667951863 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 185738047667) (u := 1209900935342) (v := 185185151951)
      (by decide +kernel) extra38 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 8667951863 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra40 : Nat.Prime 1164972730388161 := by
  refine prime_of_all_dvd_sub_one (F := 1213513260821) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (1164972730388161 - 1) % 1164972730388161 = 1 := evalModPow (d := 51) (by decide +kernel) (by decide +kernel)
  have factor0 : 1213513260821 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 121543089865439) (u := 954365287598424) (v := 99570146913551)
      (by decide +kernel) extra39 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 10) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1213513260821 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra41 : Nat.Prime 52330372958162093186633571859 := by
  refine prime_of_all_dvd_sub_one (F := 1164972730388161) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (52330372958162093186633571859 - 1) % 52330372958162093186633571859 = 1 := evalModPow (d := 96) (by decide +kernel) (by decide +kernel)
  have factor0 : 1164972730388161 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 14298003932728578975157790300) (u := 15107016636765429988061746901) (v := 4127625527472533027975017522)
      (by decide +kernel) extra40 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1164972730388161 ∣ p-1 := factor0
  exact product0
private def extra42 : Nat.Prime 16619 := by norm_num
private def extra43 : Nat.Prime 727 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra44 : Nat.Prime 252997352221 := by
  refine prime_of_all_dvd_sub_one (F := 12082013) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (252997352221 - 1) % 252997352221 = 1 := evalModPow (d := 38) (by decide +kernel) (by decide +kernel)
  have factor0 : 16619 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 205258126352) (u := 224648927783) (v := 182258895592)
      (by decide +kernel) extra42 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 24) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 16619 ∣ p-1 := factor0
  have factor1 : 727 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 74045424179) (u := 134935026100) (v := 39491801619)
      (by decide +kernel) extra43 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 29) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 16619 727 := coprime_of_bezout (u := 392) (v := 8961) (by decide +kernel)
  have product1 : 12082013 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra45 : Nat.Prime 13194317913029593 := by
  refine prime_of_all_dvd_sub_one (F := 252997352221) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (13194317913029593 - 1) % 13194317913029593 = 1 := evalModPow (d := 54) (by decide +kernel) (by decide +kernel)
  have factor0 : 252997352221 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 7844155772370632) (u := 6293036908146824) (v := 3741274245031951)
      (by decide +kernel) extra44 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 16) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 252997352221 ∣ p-1 := factor0
  exact product0
private def extra46 : Nat.Prime 383 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra47 : Nat.Prime 81197 := by
  refine prime_of_all_dvd_sub_one (F := 383) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (81197 - 1) % 81197 = 1 := evalModPow (d := 17) (by decide +kernel) (by decide +kernel)
  have factor0 : 383 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 64180) (u := 730) (v := 577)
      (by decide +kernel) extra46 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 383 ∣ p-1 := factor0
  exact product0
private def extra48 : Nat.Prime 29527 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra49 : Nat.Prime 71925114571 := by
  refine prime_of_all_dvd_sub_one (F := 2397503819) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (71925114571 - 1) % 71925114571 = 1 := evalModPow (d := 37) (by decide +kernel) (by decide +kernel)
  have factor0 : 81197 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 49506324629) (u := 61210965280) (v := 42131735709)
      (by decide +kernel) extra47 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 81197 ∣ p-1 := factor0
  have factor1 : 29527 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 36912035711) (u := 45208057447) (v := 23200817139)
      (by decide +kernel) extra48 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 22) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 81197 29527 := coprime_of_bezout (u := 22965) (v := 63152) (by decide +kernel)
  have product1 : 2397503819 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra50 : Nat.Prime 242099935645987 := by
  refine prime_of_all_dvd_sub_one (F := 71925114571) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (242099935645987 - 1) % 242099935645987 = 1 := evalModPow (d := 48) (by decide +kernel) (by decide +kernel)
  have factor0 : 71925114571 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 186518681366362) (u := 39902127631052) (v := 30741405236633)
      (by decide +kernel) extra49 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 71925114571 ∣ p-1 := factor0
  exact product0
private def extra51 : Nat.Prime 5749 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra52 : Nat.Prime 18684251 := by
  refine prime_of_all_dvd_sub_one (F := 5749) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (18684251 - 1) % 18684251 = 1 := evalModPow (d := 25) (by decide +kernel) (by decide +kernel)
  have factor0 : 5749 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 6879434) (u := 11983396) (v := 4412217)
      (by decide +kernel) extra51 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 5749 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra53 : Nat.Prime 112105507 := by
  refine prime_of_all_dvd_sub_one (F := 18684251) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (112105507 - 1) % 112105507 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor0 : 18684251 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 64) (u := 3558905) (v := 2)
      (by decide +kernel) extra52 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 3) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 18684251 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra54 : Nat.Prime 11883183743 := by
  refine prime_of_all_dvd_sub_one (F := 112105507) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (11883183743 - 1) % 11883183743 = 1 := evalModPow (d := 34) (by decide +kernel) (by decide +kernel)
  have factor0 : 112105507 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 2075186116) (u := 3081632099) (v := 538152088)
      (by decide +kernel) extra53 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 7) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 112105507 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra55 : Nat.Prime 26309368807003 := by
  refine prime_of_all_dvd_sub_one (F := 11883183743) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (26309368807003 - 1) % 26309368807003 = 1 := evalModPow (d := 45) (by decide +kernel) (by decide +kernel)
  have factor0 : 11883183743 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 17065444055803) (u := 3950183901097) (v := 2562267565931)
      (by decide +kernel) extra54 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 11883183743 ∣ p-1 := factor0
  exact product0
private def extra56 : Nat.Prime 1033 := by norm_num
private def extra57 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra58 : Nat.Prime 35353393 := by
  refine prime_of_all_dvd_sub_one (F := 32023) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (35353393 - 1) % 35353393 = 1 := evalModPow (d := 26) (by decide +kernel) (by decide +kernel)
  have factor0 : 1033 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 33021065) (u := 3939786) (v := 3679871)
      (by decide +kernel) extra56 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 16) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1033 ∣ p-1 := factor0
  have factor1 : 31 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 32543418) (u := 26333055) (v := 24240038)
      (by decide +kernel) extra57 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 21) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1033 31 := coprime_of_bezout (u := 28) (v := 933) (by decide +kernel)
  have product1 : 32023 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra59 : Nat.Prime 2168435713049 := by
  refine prime_of_all_dvd_sub_one (F := 35353393) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (2168435713049 - 1) % 2168435713049 = 1 := evalModPow (d := 41) (by decide +kernel) (by decide +kernel)
  have factor0 : 35353393 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 1628838861271) (u := 905637319288) (v := 680277146791)
      (by decide +kernel) extra58 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 16) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 35353393 ∣ p-1 := factor0
  exact product0
private def extra60 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra61 : Nat.Prime 2991673 := by
  refine prime_of_all_dvd_sub_one (F := 41551) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (2991673 - 1) % 2991673 = 1 := evalModPow (d := 22) (by decide +kernel) (by decide +kernel)
  have factor0 : 1123 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 803786) (u := 770908) (v := 207123)
      (by decide +kernel) extra18 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1123 ∣ p-1 := factor0
  have factor1 : 37 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 2937248) (u := 2480858) (v := 2435725)
      (by decide +kernel) extra60 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1123 37 := coprime_of_bezout (u := 20) (v := 607) (by decide +kernel)
  have product1 : 41551 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra62 : Nat.Prime 8831418697 := by
  refine prime_of_all_dvd_sub_one (F := 2991673) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (8831418697 - 1) % 8831418697 = 1 := evalModPow (d := 34) (by decide +kernel) (by decide +kernel)
  have factor0 : 2991673 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 4706479205) (u := 7524723439) (v := 4010109315)
      (by decide +kernel) extra61 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2991673 ∣ p-1 := factor0
  exact product0
private def extra63 : Nat.Prime 1381 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra64 : Nat.Prime 684977 := by
  refine prime_of_all_dvd_sub_one (F := 1381) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (684977 - 1) % 684977 = 1 := evalModPow (d := 20) (by decide +kernel) (by decide +kernel)
  have factor0 : 1381 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 242343) (u := 237801) (v := 84133)
      (by decide +kernel) extra63 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1381 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra65 : Nat.Prime 1853547763 := by
  refine prime_of_all_dvd_sub_one (F := 684977) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (1853547763 - 1) % 1853547763 = 1 := evalModPow (d := 31) (by decide +kernel) (by decide +kernel)
  have factor0 : 684977 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 429436231) (u := 1504565875) (v := 348582923)
      (by decide +kernel) extra64 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 684977 ∣ p-1 := factor0
  exact product0
private def extra66 : Nat.Prime 401 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra67 : Nat.Prime 109073 := by
  refine prime_of_all_dvd_sub_one (F := 401) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (109073 - 1) % 109073 = 1 := evalModPow (d := 17) (by decide +kernel) (by decide +kernel)
  have factor0 : 401 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 108211) (u := 79119) (v := 78493)
      (by decide +kernel) extra66 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 401 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra68 : Nat.Prime 295151539 := by
  refine prime_of_all_dvd_sub_one (F := 109073) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (295151539 - 1) % 295151539 = 1 := evalModPow (d := 29) (by decide +kernel) (by decide +kernel)
  have factor0 : 109073 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 6730403) (u := 198434578) (v := 4524945)
      (by decide +kernel) extra67 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 109073 ∣ p-1 := factor0
  exact product0
private def extra69 : Nat.Prime 277 := by norm_num
private def extra70 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra71 : Nat.Prime 21737299 := by
  refine prime_of_all_dvd_sub_one (F := 11357) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (21737299 - 1) % 21737299 = 1 := evalModPow (d := 25) (by decide +kernel) (by decide +kernel)
  have factor0 : 277 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 13790626) (u := 15613303) (v := 9905426)
      (by decide +kernel) extra69 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 277 ∣ p-1 := factor0
  have factor1 : 41 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 3635876) (u := 5368305) (v := 897926)
      (by decide +kernel) extra70 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 277 41 := coprime_of_bezout (u := 4) (v := 27) (by decide +kernel)
  have product1 : 11357 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1
private def extra72 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra73 : Nat.Prime 292249 := by
  refine prime_of_all_dvd_sub_one (F := 3321) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (292249 - 1) % 292249 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 3 ^ 4 ∣ p-1 :=
    pocklington_step (a := 3) (r := 225286) (u := 217153) (v := 167396)
      (by decide +kernel) extra72 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 81 ∣ p-1 := factor0
  have factor1 : 41 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 67545) (u := 113150) (v := 26151)
      (by decide +kernel) extra70 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 81 41 := coprime_of_bezout (u := 40) (v := 79) (by decide +kernel)
  have product1 : 3321 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1
private def extra74 : Nat.Prime 79 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra75 : Nat.Prime 174907 := by
  refine prime_of_all_dvd_sub_one (F := 3239) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 3 ^ (174907 - 1) % 174907 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 79 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 52628) (u := 80735) (v := 24292)
      (by decide +kernel) extra74 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 79 ∣ p-1 := factor0
  have factor1 : 41 ^ 1 ∣ p-1 :=
    pocklington_step (a := 3) (r := 51135) (u := 104871) (v := 30659)
      (by decide +kernel) extra70 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 79 41 := coprime_of_bezout (u := 27) (v := 52) (by decide +kernel)
  have product1 : 3239 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1
private def extra76 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra77 : Nat.Prime 165313 := by
  refine prime_of_all_dvd_sub_one (F := 2624) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 5 ^ (165313 - 1) % 165313 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 2 ^ 6 ∣ p-1 :=
    pocklington_step (a := 5) (r := 165312) (u := 82656) (v := 82655)
      (by decide +kernel) extra76 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 64 ∣ p-1 := factor0
  have factor1 : 41 ^ 1 ∣ p-1 :=
    pocklington_step (a := 5) (r := 160352) (u := 633) (v := 614)
      (by decide +kernel) extra70 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 64 41 := coprime_of_bezout (u := 25) (v := 39) (by decide +kernel)
  have product1 : 2624 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private def extra78 : Nat.Prime 15197858467773076069595884629476122537452672972684140846602291032962295983038456424384302400503621296096973044251197466481063361253266246163740813613568975094617882518559199500892450889432565866655612917556659467320078967013945115405256142320934837589401401182197204675631423724409521806438977041159494969276230243513153804610874876819292853769723725467815871078390434507208687500911363165763239020331731234326220750318581673701330098761359286038197700328603809486216173057061315829463038979899035942628245550003828486215380442666556290726834967671801230626025331626389643141741194970387912250369301119273473081077446208014054654789298828624015551884398196624100058371584064574820193326380038125788583950188626264209230197810497471589187375364612665893972651554312777212043646037408031283919259774183207402777992294709276683075407243481065428869446373994992472813572573732743619228867052041127387438920859582808085777461044320703606946778715063874577484468514350357149192904178923286906367858598267406702765124644319521892614696539683400179392855364240942025885622517282854604313899767548093258533141006932043068592297086867686055220217370917789276079360613967618169658667854283943474163702964444844663862547753434114686979 := by
  refine carryPrime (F := 505346692389697523561932917951919873892080990052067976201446814353497318767605227637909833516132180262458807770157173921462506473852142022189023783958804380087737230878964571741093333070379281176211270420655021267319066527377398803259177625533350325932883824915749679642298761516123870261357088195944045885662825156812256636112943849491750745813499384239954948095808771) (S := 344404762516924712950752686212184445677304213798333139122243179044120727822050545441429750606797375245562104422550623896703217570381303253661148010245098165642972453372904555107959344811226497109470809058220683113167898347903986436452708067843926152033729816720613219940141153676352214030118714053904931411012411766792525897113529632963394988533912914868377034391834259) (P := 59511862295289690537604456919689494297088410831214943583377213813579241219115843995780218023981458091671363359207424909872926108721430608829117232913145445322387117626762335316425358771912683973424890668670048692263160172831053128048729325069031957240478974974946031613772048220582677085048594189298184046689401656270968541713005819723645261408268518484363843673616720172004704293296038375493243833700138431019158877402616292522722884414093161035364306895474896082943285585008141278529) (t := 2) (B := 235528848576680446653607569421636871774613516424917823623668138164202850185434857736336299314926024508302860530833451) (m := 73823273865987369877479501107630983375604671617487612345918410383034314103856268843620653202919553213645081047984057) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat : 2 ^ (15197858467773076069595884629476122537452672972684140846602291032962295983038456424384302400503621296096973044251197466481063361253266246163740813613568975094617882518559199500892450889432565866655612917556659467320078967013945115405256142320934837589401401182197204675631423724409521806438977041159494969276230243513153804610874876819292853769723725467815871078390434507208687500911363165763239020331731234326220750318581673701330098761359286038197700328603809486216173057061315829463038979899035942628245550003828486215380442666556290726834967671801230626025331626389643141741194970387912250369301119273473081077446208014054654789298828624015551884398196624100058371584064574820193326380038125788583950188626264209230197810497471589187375364612665893972651554312777212043646037408031283919259774183207402777992294709276683075407243481065428869446373994992472813572573732743619228867052041127387438920859582808085777461044320703606946778715063874577484468514350357149192904178923286906367858598267406702765124644319521892614696539683400179392855364240942025885622517282854604313899767548093258533141006932043068592297086867686055220217370917789276079360613967618169658667854283943474163702964444844663862547753434114686979 - 1) % 15197858467773076069595884629476122537452672972684140846602291032962295983038456424384302400503621296096973044251197466481063361253266246163740813613568975094617882518559199500892450889432565866655612917556659467320078967013945115405256142320934837589401401182197204675631423724409521806438977041159494969276230243513153804610874876819292853769723725467815871078390434507208687500911363165763239020331731234326220750318581673701330098761359286038197700328603809486216173057061315829463038979899035942628245550003828486215380442666556290726834967671801230626025331626389643141741194970387912250369301119273473081077446208014054654789298828624015551884398196624100058371584064574820193326380038125788583950188626264209230197810497471589187375364612665893972651554312777212043646037408031283919259774183207402777992294709276683075407243481065428869446373994992472813572573732743619228867052041127387438920859582808085777461044320703606946778715063874577484468514350357149192904178923286906367858598267406702765124644319521892614696539683400179392855364240942025885622517282854604313899767548093258533141006932043068592297086867686055220217370917789276079360613967618169658667854283943474163702964444844663862547753434114686979 = 1 := evalModPow (d := 4061) (by decide +kernel) (by decide +kernel)
  have factor0 : 3958859429037736877470306072068655902413162916380964479057367144710444905514865617548944617905483 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 13975310296842160685084889724580022530255710866146589693505894931831039878133045066708688438905961592467884794000576788474890957721425899831789062575981780627259856667147080955963846579427875601850687224708133829321515788776957804742813345374178415681156151532796004530894372668014960102191032370467451668754675672229019859015360130357528474979853282132057049399747263044666127843679624428213385378703153638674918139324262689154970979969460139311343491614654980793881892881673092535822327774116268114703363401702083890687050686927206301235383247810424986990776429883522952355585531815878811242746686076934500382355614437961920398499625693972663487959004990077178756900302572325777567690605674429388706003247123773028988614366473720056334273950454631228933562162161858237581933401564673423454285858275895213264325491720807954625301444706815231490922176115610176517553821522069359512866418176739494253604915430398044575161243356824753285491455417665022662897622317515734386863699564897927457659063107176058957269547834283196585903300215257410353541629005423920586495536269692665857394520177509911070334421091747771128103247069790919321006076771660468955613605625091798990478092132060759963358079183635000834830816339574729919) (u := 6263263653932880095887418894543811661645039419540236876643195509527097441232483080379895678118913210640715624881838674057627730768789152473140439847580248271765596298288551420126616698890485716892638120528581363225887714812075019122080441237081050740290199406071183210996162193553489441255094993440739991851805349394100192878977974434765654727240269185429799427254669353757928518965499578643539766623046649555962345917135432996315990384527341688323806449557775938714757880398498671483397979585195320152416502489117106944460754239819331769432541335141334043187045685905232351943379787540784394191205264158593506186089124082851172683068176323043393109253183436492337664040175172591385692461593243105323107956958675462190686180322438985333985912416365278591834253331432497660517341213245286612018705191554439631722452522149925685584351649830058891719277599986192778147657313231654826185526648869176658284600671409391440295314937993831112488877002265443315767452255089051375890632245306541952632347327268720374113588276712201827964695326822994818394491209066750127785226964795502088596431214264523001505260985805255798355555279827215645970596481244853921869685413249469156925302708449414310213923550030152825238540098433663060) (v := 5759433358341522605185228695819642255685588931387760813274408506805400864431708745669701729102144808989874905430512850078470230987211597396471675363994753051223840770410204245984688549908099085352207645600070921679347964500146792890262292735416367069599760635792246199170554209426527796285176447492855459612626054097005185129797195245469705929617987811716281491450704251603054724378726918291931779040315502528831175906272775757128334726384666803127614142879501062834431732300172463294514937222392465750882643957878667562835451313150448884254442591721148219737453907166533262551656268141100487984862268359694677258307726726243392412076273634695342303700302870978013324261357648376994650661380872297339955895039863176715549258806709890557128636919855256636214019101337499642979493015153997164913050874683826521662055589862296563646027831750947069691380272587693755671893706909233018733750445898473387579161875766841536645877746346770652041628019546411063928971862990502988880482952510033236708564127889282264118270191980801510034057312885528181721540920373238237901039381746004196617656492904908694535188341646953991023346339146853150432293400807344831982336377590539760312509970607757450538512853758918496218233023145359901)
      (by decide +kernel) extra15 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 3740) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3958859429037736877470306072068655902413162916380964479057367144710444905514865617548944617905483 ∣ p-1 := factor0
  have factor1 : 5496307170451271548550041724892688009120029972254637091 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 12108224767500197108155844358032392876387931993414715631937839162712614144096341385910037561211179479022000343324830101462161446912261770926993827109812435985129841283731858383145683720068085667965140718207318323295835018113111590012882509051873573532136101231420194599130135532804481249561189908574464230829979625382824800308163871244882170654445972274694532959398695504048421452500242635974984099442366823280360865595674082398055417266470678658488257355244343959981507494423855755172068017899104557877036146015693641324801784207679374889331855858085058056692089020970513356703243723810941109042256858811663277130112206069651727277429488314654227973697764547899121563527098831126763788698800761574511957299809256454224012364336233309353168974006506947690914804760171669411943275851646110594413429564559793249808863080712809200932930057371288705989571365803700467147330409082687939073741334874796101792628238796582435311180672120217038307098078764068936143698827567321685283638495032641306000300815780394470072356357348990338449658558980542040255020085167010892349800855342749372521119264737724924647442349352525763637187218427935354522725344559210306961514961512348856796274836187686445826835063791099204390652282204055645) (u := 1088348732966477278622077025085696553583280885109291647685068610006982118386228935631179758558230407999141765854841066070031260316025554550316704237878309246739137580452413840484928229998624835918044438547623768197117205454855167712365424453672168700503844191110207402012665528248792970524897246796205834518425181497390131618507050788655688531248904933926039887479422721444027552338898280665439889840338853778804157254120649612320125406809461765019598569383933144062896022177124008370842645391686931548989449918392404601405082625205051134721474697059390073570603722610727935820138137359021188182943251021952753904481736115504765331357837911974338279879028070179931649429129533027774880121532665484680127924047764279216931916659460203325907291826970249086594336755976536206061251188088344569815018435439845771397515886301703490294956859810724670654426549287146575717488845458858711778195591125953111195449083979475841427085104610097688731903670589772391267980752136831490993670343904766789315808352900841273816273757205066196235795310196611083557744944283797765315737120665733516583565350073345472452466976470798274343445786870638148974226723734058327769850476385926607949627121650593523064396345626434760911322295396554483) (v := 867093946961404406014738346438903858523766862242209384730287881030006855394149911049040021441742810975012925376444131779934142655515492924339147557291955574848674087585078312375570350560476339679437156044493000251876770672683839248450499134937569820109179109967489424505009696850025948215007976118326682094815670436375540382435015215891922484798888502867227189540064488850697904144209486674299475671947978392742189989314626047432828344975016047619529630308435045782546865186057326606373972748970183645525265604272132482476771144759463425318565426998296702793895359855746797539017118133944601873677261486857544110097943201296907855317435375747549816022451464030816522158557241818945079944598092910316111610465343626198229780621670402948457535744983979240576281406065845699846182382210301756209661005703110480297792994944775193918395344100594555828243940024717969642316377358571685122687425744621268658009092339529030653011063451955961781156336021753360401582591048655770241756843622242993042188036698760045948999405128820477519480480207463557634829038260940649868923846184261312494571025027221504384685264873209051993589835030463303212066206759723932113980516201178085827030038048757103627542973155094407618454596399059569)
      (by decide +kernel) extra21 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 3879) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 3958859429037736877470306072068655902413162916380964479057367144710444905514865617548944617905483 5496307170451271548550041724892688009120029972254637091 := coprime_of_bezout (u := 3553092142695379412746909563601974820133531998648002503) (v := 2559207827206389774331039324096395808586946103633507525697722176860642335640375219240029872239428) (by decide +kernel)
  have product1 : 21759107466628740025247248266073800309108409368174694698665663633006328729444869273643196336290675942309603533107795663096241138678674630760034704069953 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  have factor2 : 23365041083799063007245010292408927930007906086731 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 1642627574217858491160330772155790075177154165547348668403330434135129062774540679072111640597375514149734367766282535961698911486739844752443041609762044033908856805191161812218960403697499125378540177816119398220334320129108438912114968705420597578828588593496603883678963143280373852124612980585684531236103249746380210342090571141308131325428957873339991133868819864300276613092803654000302092600375029642729062625280537293600481077751894917633466287084848161465384694265488417012422508505499155763744138687822809236322913913513203460387720037822579445055455151482034188146665510546449910200206478766514919468647059323479014003093904683360537960688346674094408316912285453000761911765129931384276377566252375948944569202338383482401501515295054603745044761973287961933368870774080799358538884967375300466938954586346010309250463373866856415839348763814023493645163169622553136227188713225304511028993789016518010869172072492568894215409112784062340624681243155221840380802023467685777952006329743758557426892887447020896840509743426271597938312751586313980660535458316370222651168743738385400763852305883564082366227833060173208081108134408790763638667349084770381151752360433508422338876935215119764652395789004551658) (u := 14469133895539229112464544810248594993276036930835651483312935426506810591956556472228771959357502958665538983514382635946343456026634220765497512954899235438557229079310207608086976419968721053550173786533786505164115418405435141913018114820283115295917520100320177465802237873153748383599019464893951559828960670209236193642972769879405038892872629559258735293166402725126959006851787508847783918415996544239133606187245231262156363367766896189470537539430756496923358222405292659588554661434485827001775156485107328064433273827431115363288317398090004613015146495145057397195486225336193942863368972688791680270752441118337611626405383534741836703042205573466598295646758456455293178478676723828469299091934464052591598038801812560697978518758353682229659424501085280898224550821650383227944332988145001361772320596082072130246656668710566947377847516968697710653112040361892322912634784504952311737524270262808064446298816781777741109953928535861562499601557687185369565267172634124168641045317269766539586498186479225426685603782320425170923892472993470404082075027287819934632342385260258786332684124205459192582681691191202262510338598729565065475374926430863831826046197826416224731006337124770921322806111525512163) (v := 1563864959149445567850924890670514605106499226209297858421595510114827130153065628787538459532372843849271014465757824351809920802399858584937093532383756654559761020992748862718666716188566805425765558857271760445947854388706303615725925128072573196708370359954059134736310150012086097963111228622996648396076095785522805712439304285143589594149621891484864865862513574045738106694590153898131762123757412825688274759490854846055733864236086532988199437552907748330525618579901440068317814855792826222856496026259745349512579172474346966991803040042355070111441322169561383919299390520796179737674526682013231301857716356138306971205439498046800902135312441445935212937918181842611530745797571571280566351651416724512523164488668353741476307659365585883230152163499602515842096060416396435240767066491174247354795080513131418583250721203878895790008465507467797397922048983812517960883115602545580546606146450081927831125000260560587653198853201314292247698802252946093398466250484526559647807012876178138725784946232533528683770440677235742656103734538770165734891674215963619262665487509546112807486204302860245884975444534102149429191875620742997416307863751815529480091732801081764052469651373263928088504022152831710)
      (by decide +kernel) extra29 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 3897) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop2 : Nat.Coprime 21759107466628740025247248266073800309108409368174694698665663633006328729444869273643196336290675942309603533107795663096241138678674630760034704069953 23365041083799063007245010292408927930007906086731 := coprime_of_bezout (u := 17699516883849561106538362116412389112487247905113) (v := 16482987922076982067214443933713058188201942423471370955156870794034207164883691806188210928142014248065005172089708525224992871849547018373161554728648) (by decide +kernel)
  have product2 : 508402439904579460045680131409666176074546530744817566419769023614974397906464941579168585242203896280994223669596379375801801635820388260000268023179899284498476957645682891590682690306236967109093643 ∣ p-1 := cop2.mul_dvd_of_dvd_of_dvd product1 factor2
  have factor3 : 117445735812304244902564460078011 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 7040392673829806757803242567927577349402011843488256942469043939659778223499722228795587344363727446987564790330339820007924774810841518314105549854673798706087764402580473805549564247260209140110285407046610599248825579706575648076517827269146033361518467483960460863506874733028935274383787795804010263577246320690795044566407000346579411165121016765072320021105289776072012114999313775755651071008093445995599000648028618708325002636505860691114306869408632203949212136493326280896367994892037201885741413173374726595276570834648116460020843665146484823329714630905409326699839788103198629695278276933065217096842008184437796269376545233176468555243035234677764578777012982559950745143429848421222147120862281233576750888832332941213967234436882761457200048854608743152014027156704546579885559767803203719594033396802378287438996040998359546583747056868064354738207616856290054742886847863815708277957957011094693585240191576449538412927965101546199434829128121649568692787771789498804247802342409945114478069798698984435538922538736217758111674555191132875269076487666392070441551528461831785164991291346441448417521370164343692081398105650693871380509659155757921153012110430296721252535752023393163165057442272012567) (u := 12023929043284204370798224559342492286540826509909191859728064048571448182918361460747520931657365242734995446466734117490183094557378096787754296678528881152583587799111883712567088257079768505569510048714189948334770477274026044274127161073247177798606939503903932173750732652011694998498221913734439705730027843940750962060661703629531546697888562178426690898202680676906461388428966776127597669116585921271002229320023252309156788960053484420917803673820256578280667872776835961838584282744836438178074481371076786157929058340937428606030229731603078631509668679459348843985325173126776748242998680983693714743268825142178591199436958952977858863777429627208616133212011149842874934524226624096324375322521472071654022139588397573202066697671158976205045792149391553889509006235570582141541039951342487739156070189916492309257370076134835915254544392684653007227799118354109520742749162122607793918420376724604657647990405300902911259659602646260313825093851262531475353914165861170449203442688868064826447606053157730368338047346302473274946482657340661710604856569195745143262551472139256685035113749456201733267077542546600368891453487639226948755606321852314034969569914056965698332680073264101615832723704247601625) (v := 5570073055127725430438845135040874005854403290696630974556598735011718208888593748064930573312690056933209626121585195470976618899826314318288449595463706452656864160096793609954159457513429127404155098728275702596590074434707610527282218232328266460979620236740467155391586524571221937428142103495558586111564891139900407167713654927648410288151726199810790320470379734420370306542610898374905260225742752737533937221346327914777223587344032584784164635253568950472508002994445906077787192365783919187148857987063348012023303767745878892555595933568961994722002651138390710661512589886142980752922792592753114862963174921423143581778656852646286674275111342723789640141336904481258055534548046736875914509670915452624616811869392774012859713563472850335662037056650741040404137905993287391567370831080638689159612912904468479903497135872162180741561843881079415089934992394594833945675239467430453463784876249192836657021722553149021856339723521853560809306088111824603467005361842533136265437419827330943448370720289707339400813092892295793992074203387349426764923867499842927860491328781649779335952483462740007914686607156198983425341134199402656955404866252019165289142323996819709265839301944547765953976063457784631)
      (by decide +kernel) extra34 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 3954) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop3 : Nat.Coprime 508402439904579460045680131409666176074546530744817566419769023614974397906464941579168585242203896280994223669596379375801801635820388260000268023179899284498476957645682891590682690306236967109093643 117445735812304244902564460078011 := coprime_of_bezout (u := 13665718955719433810846040326496) (v := 59156552701423367566863320979148298383024582621439288142651921847906103387190206702835674613854186842372685013412504514610857933143244734936952065525223545282825763029886643702175455409337835094565357) (by decide +kernel)
  have product3 : 59709698643364124604278860713459429386881080939748547548960359045544402594594086984012918926152921662718203937643817715509404443686117150768719695452373199349886113709451530335630858015026172202072707601844532406657609024875284184073 ∣ p-1 := cop3.mul_dvd_of_dvd_of_dvd product2 factor3
  have factor4 : 52330372958162093186633571859 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 14529259726355490308622055166733284203482787367446409708522642428371032580540346137624596027283045357551913034901250507956007802550372203369732943086985469751732763212835414128965653815209504427201398862724617824998779709090423170485459653332283687907991034224209644323138840503337703210589107530267468620880684055274918252061340734797714390166130277049620945669477471358575574692638021748147894477394859709454640335545469029553608938030868491799490663526352366790530575792549364198426402251338555675693963204682060387960330854463162037461569749316642355861076270717388513840121063734710893900243981235562622692530280072793468823960376193926281493886708707493875321635952898253966420297834313598849453004218344910494870780636537288365966660070437602965407220058073217168614219098537759740662229513510362868894442216478872643246580593340629717267019369585561391215443225819879340827504907924321106617390629454210840085469071707167684514526549104132216373764549947991878115008001470645216448845167269744512220742230053778493429759480353077248285793594642152111565613243404240466206230396255351460694127368565850429010259761202782496328243378545419760973690953386136802173684285682612188046354759381483603098635507211663155589) (u := 10134501769963822003796263120553011797669181796310783187219046476310659523273119094787622236785982510933413957445734233239887936550043545771478351800139148734781576548844511761992697250497767267946341695509134607249797882116691913598891543209238923319240889664025913865763976700449810574250412790700496803153753120116060210372229574236124919448919043521399505945098927332842040175375988634947719229614364755616202971780827384173440147555206069501281148996534581599413544685187231069612803916692582105935154190895660908707683516888855598957085342147891228917158826630576062859807848746823715015798471422092010589397094020545718053777173599003063769740428027913772483695365595148834060039937022229222694522072932254239454476520858423410435210689232054102155238541006248969176623799661374187324968860682341882610050084847643640285742018655570864477755390809666436966243925280444448071851970772842197276109721542002515936007992175235344329357876649677239173585109802622944631400641317004539162476759541855813771612515548608723059303476468940663940759439401353155613813961485875956346545870792024097029070775986958514988117623042079447558474838467105436459843146843095336770295179159632537754228882234110804180430276528352965059) (v := 9688655064478284386552955390499179153649420197537324001376947788637215360766258155725372713111622143022239454526216695380174863371928847859943697396049616132898371516896114478512474750679613213445887069319531575982761704981514292507012334571465738140163840202001942063168574310803491110973491532758165715306360694795143432734203244315947299583859419920437667131095946506782703385506282460825202751052873130611022250044258247505695551194662482240470031293444149716006412232685377689518851339186181653843701460083710016938004869651108456563484704826097861729554900696211161783059793828007798587932123373061965496462103385040602261002713728562431176597297004806786634740669290870917776773778741831052084662954410234265908671640516309948231162843788841118933924074883336304368052402498367972253754674128497748337196429431958856924409884735312073878830510384494290019148325329264169462369461508854443005430334253528330396540832815517045861105324474947519853147140018859956828588494320157481046291687069544108568025864171603302097753778427050768350112054023532367232000847595348128576675505418892716512379947991454232354449191084742453153661026436343117582209906969280690213532580050662303667152335695906600131686502133273248729)
      (by decide +kernel) extra41 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 3965) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop4 : Nat.Coprime 59709698643364124604278860713459429386881080939748547548960359045544402594594086984012918926152921662718203937643817715509404443686117150768719695452373199349886113709451530335630858015026172202072707601844532406657609024875284184073 52330372958162093186633571859 := coprime_of_bezout (u := 18114812441448804386701549919) (v := 20669258228385449131330135963676709258478347011149202738593877133794822460768546687704332638690896258058212342684332238087695589873368443070932868187108528468195910711510692435405615899329809690558676703822500533212546259372687278354) (by decide +kernel)
  have product4 : 3124630799226709807665130097255680446422287707098916757986265546784936925772952366013706885650700434886169690232382558208154850703181293435719484881489284228464369364882105534869621929505723806506306694213369932408060731223209772472635006890371214070234428801707 ∣ p-1 := cop4.mul_dvd_of_dvd_of_dvd product3 factor4
  have factor5 : 13194317913029593 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 7012855529567241187385382017060185336519057022489045774216586992013944077900502840422485232652120200601014605488376797807472546076391222893831532929986756077264576602852695967855288921868200169806529499005936241171159041699248297416023785312982447047184797393311319290291296711691064065413204674795196715434469169150440210181403605670080646427403347440460674353901966561616528935634617731888477251121484355078631940957502685274183997378319238485028945415710593564223347665884910397283319588727094791353196069427833159691495415448528453290623583550073408049534732213391213623265437571480049847396124072200328085798635553470242873030456280983947014395760385542842513361818218441483070916396491586244139533255414716490907228571575342114643680761222209215112038190084837273531410296988450032157360482128003290289247875634327056696170130052666770446599772906344056798689945335763406236752179204083326409234442775443057530206368850863058782315180511694932022342049420690967809226133237223080440037802705606114698611909380824344949100263781970760985989667558560839967176825620789241551403749945960673944796463394607287354903912568025574684925915055658605826403656163868243741929346027969101856606242079547956401641979823161082903) (u := 9435884956011142882785151587819775252047779960098916383685222841916612920493586205919076649710591980508191478051639362641953625068369317012607101135989539014317364843601983100684452232013829423299810521338367411483185773943347583439480697598884766116033328524637978735118216812810479301935322045692879507630025797349573480860721232362850115338934995983729373705552851095133149545780709506874285524522860783707070600866232045526335030727806925924869187852163070194401893137201285803108619281911102003458530317710344176978794388885592956056269749236263675305708439719213079495289209239979444535779011510750084548390379569877196912449784112622909685967164441620949714917171485225816117527987297197817830613639569957941325174299293267931596778101592911932418880445282123567074991740498372399373814238671532243822842687798645339713093445926390927332951053136261985102528158947513629099710507327001317486510629785873872726482158415808626790727878548177460158067024983230115344282829983334098555134475539037379582711771380735818565316752129936185592691820009451868858919893994883615805893144838103670356674156700764928995659767103925508474290143646759111262703955117336400089899344787083585451095780432078403997440479817166888460) (v := 4354067260886873117162707026761819329032095733470447471183863444671041673133546509320310862240950163091177420458235695505115222592879202496917470658968761529407642306616769796980430604273139168882072299598690421605438864793262258306083886589913919868102575328601815597505068324650787489030628534255095123409220663499619945852426262228426275348365960098224128990356189149469537946831283967339098786274835418034923589189887934056100595117598813592559136308740840357688763374827368276263653282244873510154263575812832774218738362560529074937522136174180716229679958908149662891066688759585101308051612337910771557943703597280894966296663007737292127975864728782813473767699167541918962326812030345113011415636366673913427857697779850678113432640111110198171806899738431576035879921650551808430460631503909136359066098338773110919396022666578686375227610475544691955594485541198737755126526721757000270131765466355702913370209953876748602002446074196009534743983148207049206064285226826255962618981617923336306761701420629000666521246720060892580487244303570576459115892170181363878305647177307247977732770349524743597544703987266824485338884224064922440081560810603417790050762483984828018573757057542954796318409973984018861)
      (by decide +kernel) extra45 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4007) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop5 : Nat.Coprime 3124630799226709807665130097255680446422287707098916757986265546784936925772952366013706885650700434886169690232382558208154850703181293435719484881489284228464369364882105534869621929505723806506306694213369932408060731223209772472635006890371214070234428801707 13194317913029593 := coprime_of_bezout (u := 12654109080292024) (v := 2996700491050700316908613333747835576787509039705441300576309398024784553004227701354795924685526739075857978729764626091385295994680997437359348645314473947728275140783053597738567583347450647086102009582688657502352558318497043198167179088380235276067246473919) (by decide +kernel)
  have product5 : 41227372125840950962570326771034290850201514807665909402910247555538320394627223412234784144239923036882540037760372740077669626355879512562282157431609991729273725581485344274501654893108391577976571247537221477269131187980026843511430820521286024785358519385666242529019915251 ∣ p-1 := cop5.mul_dvd_of_dvd_of_dvd product4 factor5
  have factor6 : 242099935645987 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 9003016427761809696595327902525700405780794888308527795674922072918569704195174392030284846951507686703938347057078228556675521829761194604632952322670148058036080428654798547223453533752846218004207453780681907622433534103006764188079425626495430302243590877893048083889276508794370276692337369324203171254403895859580122648317387830547879686197425508138865313464726516791086915960461667128856254080449496225155581296308942321489839348231398930796796707155603623624342117606149589010023527596430567442041302604230858902302692724601844147260038918766200864800118494387082409889496856923505411710014097112513704763456676389658855446675911447159432120502974829673364156622476896757387227172386629399949741635532528390312904422574444074757248564634774504955328810175490043202288553477358678382490867582506229418551397179378129509270648648235772416880274350988084798982456664938699488912397424021038905359239275584226847675211213654101411944317223864585589404472593168217599509966505042890421218046104964993793397201581837512111847298133896816559358692444632756742198310080022895581560035128832009027313376069234162097389997120555533858214742705004768646518438044249104254263058151506358519940801525979791385072986777220865705) (u := 14928019739073929740062511424323263159039771000341026552642543163671140440582837325481188303019283401082158678877078383355211063593910277402720144242682067669635070742364379501216041374917052354697723769897852382429847440538917469201792512947917077614154005918925368269907590681449896807026732543430736987421662494130334946389125389896095333042290407019517408976061321147042742290459754561228232811986402742408447805046699025723720326132316447705062563062624168363472401961438536492646108464255073823468829190553385752201955511142583899680827513283728523411491751097625412636383490224494379420018846573002499484343639908148266763890214648766971219057386884695007063818083736990272989730673766069525585633767196623662511746564611887093025500012052438756698814422881158555804044319442945495289904674389343972318687843336826367754493589562937465702215116956325503804806435099783987895815521442671650660175370899434136745256938402876660141694382202719468942469894003208314111062004884936885930429691318860639118461669185912895674319369645125951934160935178590484210875130694936217978947261592329027887544367605527384937268023479096014756179470295980559291049454926090176581310404412232391410784155553993361371523275240203577980) (v := 8843167425846426806908353517466552423208092631013188271315110745375696748211642072815831581085795517353176401553193530868975173576324726995871275868879122685634882811996859831868675167272145080922466618307514932516156192155747607822492026517854826343506181950405313454233393231331327050732172283680374208223833950407020093937558044331151592866368282274737750648544074370727129188671332642028603881023672366920598471086339982346337627246086300795559585872594060787099496699246856393903481096179018569930279627153073809312977869245346698075977638881654194277818805946038448694869050302634803081414466782769604713193939706901443880462704399614900974006947965274847878561378526954630161229566718511304876623684039455091974411572725826404302347685019257506870274481014842419440015335595491914360025964047980416211818114982618576931688123611035304606055441848231252190119961222426941199610377420338823894504400591318744180570004250521443181296833206149914065992088723255312520268559061886098582217359526863817194620742277645605967913521598778185571582512487404006570688765770146703960098267061469068104585649671626751649934182304113862880154689254985403560562239199856482457667686250338715041188512820953157454128710543021471861)
      (by decide +kernel) extra50 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4013) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop6 : Nat.Coprime 41227372125840950962570326771034290850201514807665909402910247555538320394627223412234784144239923036882540037760372740077669626355879512562282157431609991729273725581485344274501654893108391577976571247537221477269131187980026843511430820521286024785358519385666242529019915251 242099935645987 := coprime_of_bezout (u := 48570765432829) (v := 8271150570912453002447593899830470723740602249034111106888457113623603418728183910459525600549026284075070035591628083637337180696947991878175372685320555431081174040070667523254416187959711937054261500698202771405741739577041201386272182549705530628518782103457068366510072994) (by decide +kernel)
  have product6 : 9981144138519252485832081933654079377445009915286580114220137561487518345207958114096575616458827496619380708603325177321285616736786285779915732447423509975781150287703785219516445898866474088417085880833981560210287728553091528842026173964618674173027681787985431110358336108566596678247737 ∣ p-1 := cop6.mul_dvd_of_dvd_of_dvd product5 factor6
  have factor7 : 26309368807003 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 261340095356806903143490016262007847719875981105119689163053896344361212868030016586511391866545288417359892596926996787057464696695378635736411404329233412722432715845985298571863959771312036061590127195393327433419047891258569595882174661197479698711936839138068394464819743566509834904040505005851082838324503906553356930780647541174870192962971909834383982719277665322630414452828039896511215152348252860473336559315479188256673999308791817702255710527978227340685146768428677855189921471881609572804572593856996356632905708757423761048287712636620670626807911297548334709221959127174453626628757434764112209943132224520570760892919061246063654370389420050395714582206304474147055881470516461543330087011100278122695434473384746098031442506254175810106215653886386545844278809916829830635987109079192801206677470174520071427050606498496974398167352267367170043362922936678457837403797726534520240869638653664641253568510427143532479088997681947548685088985831749162436416915032442523724089804592554966664041110402630836543219790782657246818519760026392050721799349153399493103828619614331817548423916414190261769515374638434026026749879367329265488468320782311704558663517556806011028861850622851260677003697923930981) (u := 14315187598866618317154863573616374010097821709089020545322931382974358418276999822083380309769208958952797237762176056690627657988467972939636094946626688070370202680711790864844773595513134789955236900674087127831095884189492723453518878983815003091009813396037303464339742676880071963489777013904136696284779696226541620958002409335642453273922991079402931619117305581044888844625229573541300890523982994483343211796611026194286380371939592998372104475620456388670238138469214103484795021266848571599710847043431377375848490592742929907453928117767416551414566192036525265063502448133494625619460949385449287012780329019266830589019239557416533768754413786629871393212215372639675110729959556570223756742940552532132687979793257355509161113660121331231919011084165030552460708560111829321531721286791862101114138386707573640208831447370694224229482808142217291704446768357874016414999860766345829144080175433346797249628113934604402857285095022171413537673971263746425757527306498253107415220630438106662084680526643109053436423671296120576514902537570562258222653463187710501988273030464230024365818410237073710873558182514154104937601211556610419274385323886108571779632950153364392014448582558849315187902836446955005) (v := 246161819447879443562418104603019796994367592936331694339453137833257895562466506871405096961422221444966185310696487008573409015799561957458711861824561150325977030333998137838167893959585860023296499518886865572283723592950055927482590626745976497321401328753382607126195908121351707939014157572567527000299678941263405082354834026067267436088561458859174956649488167051611047668898157954827785418190166045840627028809270439342545816143518196554632442823479603103963184769720266045584874281010018840548326702609121100942643861805836216387616009942414336126631225024797167508406851253053470547733096789359203578948429814198128801837233845729528357287080708975259398991135634167942505464220582891317048926786409187197296734187372492117620656141270714820062865883587390321207735354146022549727334648632916771380087426401826949418610131105233248302895693728026735299628957145694480167909613693737279694737558179698930501378243118715771996620203697539473832251807401609825806338050272628724411590480089639618661835208951882732250362955382421405847075545125147629102876514266154305569552426293131961917561903534126298716741081981928593323539947901053737516071028327336747608949360060459198708350164469192699579463361392042481)
      (by decide +kernel) extra55 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4016) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop7 : Nat.Coprime 9981144138519252485832081933654079377445009915286580114220137561487518345207958114096575616458827496619380708603325177321285616736786285779915732447423509975781150287703785219516445898866474088417085880833981560210287728553091528842026173964618674173027681787985431110358336108566596678247737 26309368807003 := coprime_of_bezout (u := 6628971952875) (v := 2514873125129295088467156267942330619920146859424473567700811486363605653502650968430489833669763312493774883686657670934639629458918134311044442115034276309006545941319610373133933319233840397271910639942583421664263520366075738652571445804284932093090019626226321611228390576637776319095958) (by decide +kernel)
  have product7 : 262597602256159251952123343622604375747054685461178798352515644031791420083938973690210617383520961666201209249075738098820185597644526093373712997198141608072612191367820385961036740710799239377570838701318924863452238270770220375518003526568820146459444868002864971670672938900474859137166527036174502211 ∣ p-1 := cop7.mul_dvd_of_dvd_of_dvd product6 factor7
  have factor8 : 2168435713049 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 6759342209111152080017758659676031475653654822969052960128863637581982860731772047667042841945909855167579286421367249596784203048676585657809633971610828814009571223535585571319174219489015990059854328902993290565635820343800520520116334957007653191602698444755275122329247569862270622710153195000862519976516806903872957623197113060419616476538309656043463787218579652250266817449840894039698232639561060202396341141178366293489270864104196319285646161492318624711036349430164903146475408052108562828966093220634732136176134649335187162189571709793550387579208837501907626076090392954535353975492088753403681915396588564612672831557165206203901263089072457078003199496722063900409255949513173640971887401997504154661560059945994672957155179933909001559490733980601165716983032565441662514522196854788794483392855842842618549188078741498818649464596139941007097269082728880731610971622672679281891538869660865159845771560695944150535601472403441598341810089598782443663727551493616626985931119215908293864900814926921782253802511502052605726904881049762749055992036398666808633366534603710320370110619260390191362837075393103979614885520734123212478766802532059455011967355181185629134828140961740599592718810423003893211) (u := 11070729538589373388217159639071510700507199231348173184376406045989122761719265831639954577734580735322489178562461708389059173188210862275068533804135058581474792892790635293541371259373134716769597588410201531896991330446738013222816591833103631242534068988573844745722119833151084562295143477779222686276293226262525975378523661071688405303008749785437310903036742101783234765867401613695966094264815729555346883429254831512936713257318508130139207633088569485606273538208357304349469205040687573489388994508347617229127998234550661621436109787472268090514924981687751901284400992725028763325237905935605011114953534241498082118890024255598238005868303990414932810427368894645095195180169025713941213954262306021949979157438283920812299389442813829039458758795843519418011007696191343281864245441105598087845874154424942597244896345080750394831334988103789653469795235610810532086719319912137501211298122225444462091924919930757696143077922098562000016097666319661354203937739592815677480655819619325190750990348788351923203948052058106771835960404055046155804482545667268175857386262920778584212228376577628074148720848141969044352231563807709085528073862960426535858601096597000196419192303276438505858382156776561751) (v := 4923775913199805899127962138363561032486522821709960074665833473714409210680799738187184484484307196702758944471081795260961699139028854183567190460807568081333271602124213257775885157554250959332499580207629314152777572842558218393747850940467778146554106349041176196316239460610776772206087199510952212067120660822608949818017778739491358863153938712936207649242359688957811714755981725913615391202142809239348891762225452680360976467307409725045902983810187173581341177883867842846505472631713251920531890481205723792525517190942008062809069227165241402601258711123906054101876229860727959848857267448560315374432248135889169337259544667522608341150263353656514280103979802444120430840474833476108294294155893898798223183151008561627130958433826576470917005632110734631510539946261404637349702512542585309055430320334553981365958258395725154667475595307945886916899279766799205233099467715713559420302723839554692355267944585537418357246488065277092557267731860518210125739701321858267775609973675854540032104735569885847730596758070804744129399249365317072944293479401125987990287412903966552911602403029351430878512103299167739768741268622497659659501932960274812082536738977398657574520190511996320488820688793988871)
      (by decide +kernel) extra59 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4020) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop8 : Nat.Coprime 262597602256159251952123343622604375747054685461178798352515644031791420083938973690210617383520961666201209249075738098820185597644526093373712997198141608072612191367820385961036740710799239377570838701318924863452238270770220375518003526568820146459444868002864971670672938900474859137166527036174502211 2168435713049 := coprime_of_bezout (u := 1194818334882) (v := 144692520965052003973689937662787269866767024545426457794973832468865609309973452904505247637809478315902103340739586836458463534593781141544815048490371893356716785019927019199413113486998858401313542438159298828664268040586841518561474871548774047269216579543150050425047205473070615326649692068552930349) (by decide +kernel)
  have product8 : 569426018893292378658901027837880166277492048929607661013618247029005089234556507846533110937025791212887214301125601988521124782062828154116513697112031137038610311756730041264379093974508875734389660556803467973038109254432669554421250519872156130658422945108496189419560859066319611217799530951141993319102412051339 ∣ p-1 := cop8.mul_dvd_of_dvd_of_dvd product7 factor8
  have factor9 : 8831418697 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 11307170181239700439271545468797275020928125972604429938619547531701512270612696520785255908633255803998399175646758728897863896588391926294226217394731802268964531903660565030619480855044335321561168418413030216031368002077178707653061024844260472611008034682953583857568347634989188525525906814984494882299292866449520496972619766286615507324792295997293426570118452080295986604020628624260510563338902026618864868622374417761278392142627145417455529323467297165120946402868679199840833797179183446263384618128598357527142745231576512610267009886858920602256506617785249348076164630464707749087375066464729162401895860550735992710565335845110219439646718317858581523003855902865599523864830158249524518981528659829365465631835105939858859166715186598937687066498207456995206297145373327694365620294246059178155453925418811852540518127010081356496965105223307917361240719425896982512150177763523146005611797401307325327466605525693443036151737218172193331158835001226920084546328149802810354288440734336639863052279501933670645770981611373077554444950768312854410211531084294080731723568779555714207411656658767966650159562715329464540842808918052297861779816552392125989661229740523325830781682957703596713610583325100033) (u := 5860080891018463346041965195419509399852996186952292091720985330880891183853392706306732367035343748191390777517643190914627180819608204393798816980993086125896702066730698700660796162564121813802887819265469700495539573441181998276637843748172768511812795448752096423774799674496582785992046008525253541626164792734603601625868493345888668942553630248438939156397849023902995429017424723859148019210060361029467853485178038819253301845602209368876334460342770644813122570178302092694527480333079268362079349710712587793227680371327007929673648935961038568621903379331656479774756104504731087451129588093638652664506049694482951107389813271198894485514889192709172349165079526267463246392955658715122156045208191191605052410506762653678687567961129109662075776683984576651936019818409939859660716303281922698350126326984542174692404761541678536183964995794164825006384009565873132163457881151725595505363692202409109564734161212796885709318531544578134016992515670205362371714029743437738640799932487832973015294856633214867881812380078518974276361861333245369753671616899792789797693076094338811014031172676791960525899235438205903966031367707748688748263334264670866210445242334465779571362477385839935860571464762115091) (v := 4359886101787449934349723779611339683418131509827063229535306160013662553180250350176705435948405891422244710677146318519062515205020574976017458595265850995200895158591000771689183073359574578194664487709059885505513900795583291622258074695963595315179704327714783278914570706943091138030227088150307720113621476911908670800779164019418604404973892341184374722873424713291035666294196863769352317468829531619109184654909637048778040140518174905046392144366951452913124031188064900250779064390125185486939452730991766617409980195196582734596258741767258249917039164864010332076608533961175329966542109392038888926420923283291308470240992176628821664639036282542846872761705526701272065435715033581306400141661229044699773533222125854693853319736934158047999223359595152247775116454003012812413470033536180540733835849398046322055001194147778798993432180975394556957922260390275374255652010384535501372046221366193871414732729465079699834235023095906462179854098265118596564059461161241691151277274806742064929078314374308209048337647086870646562162613363711718900998744019056013531032579037258702633279372403616440271939806000799236486886821283693349411610867712339414773454011019922373853442370500172223125536024356461909)
      (by decide +kernel) extra62 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4027) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop9 : Nat.Coprime 569426018893292378658901027837880166277492048929607661013618247029005089234556507846533110937025791212887214301125601988521124782062828154116513697112031137038610311756730041264379093974508875734389660556803467973038109254432669554421250519872156130658422945108496189419560859066319611217799530951141993319102412051339 8831418697 := coprime_of_bezout (u := 2129852849) (v := 137327157758536357578908157314097434221865448147438488190396466629342539815233426418128004774186672332023734294354893419916379140025390944392506337506011531523970003830501172456281445798339376634208829405368050414319006687349531643337016270772383565391686055113813071560329776538879040296599210203560055972084010278730) (by decide +kernel)
  have product9 : 5028839589812497560775822322719972385308512171185775934350106158432320246374215761898899722558824762088710451731206429546805840779779710788962576581131786687288952318145384602003819050622397726553138454124837577611529449963125408030538490855319929701999971317964977940793163348287676977486645716839745593300170129047993368485283 ∣ p-1 := cop9.mul_dvd_of_dvd_of_dvd product8 factor9
  have factor10 : 1853547763 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 8975830168999992280186524766785927823158542839440597229549146111135470759244841023503111776248493771666310076505166337065919781796070765457640183962176454341481371970014364327247237033074625217990789052227566848159763159387835187979623197406784976718480276195525306694802875921764536617158373991949866690230257090623681714738121428407979339431733546946846344015408186684982931912031192764174081542197510626579594915140942681004657405229037488631865683666248028158177459149955062625184585266228587227474163765637882897307734367628633960006032743001030612053394805098071082060426200889418240312970851768695267049890889738555058191926858312620020434101402065317273127857354683723267288689875989199150923758850953284028370763018782703801412937711140555037287444549030842267713190892412103491946125317233351355999762252794380800261186184438390933269052637567336924381802271531574479369031509971223018332734983165392916659653074429172969056372839957888946332502159346026472382839645352120507350842421328013786724860335602156946299213544699563867463260737215455252737930394984247473136250324756431528844024871403354238658709770710025626474121822431731305270313410551295565425562728307038724005555049705130393996184797635526506157) (u := 550730474415858269525728388656894064408211209982464926028097326880892705054115693813334410206661224329610239243318011430684320446604040565463510348782053916897163233734115336516737570408972697910872721230206548845096518607668976770563474896714555763779454374994564370977831908644359584782529325318481610219364517333362825741919597256442917142333164843046624600357709241968176888167034130997530938789666104727670092498325592793818575075657380136545867617916818602151872320601800227259417781863709137878927493466978840895749983871256959719139925302156980925074455703229701575822569631878632780728312817054936841598429529419631707479074909518089695263453613918586152064221846305397377564650713345987319786725687317208992696207268389687952086309432582864186472561189171635553446312784842194528234849714199125043916506251614870096150012970639393556714150427422590541637336563593029035531507594735476763267799879790399072708667781451844312746460921468666060724579246389834407275617169763422033816162121382029825919099421439510347522052285488036791248224951540637139515048295496089133766855346949158469906418230972918624217706959036323091591675793116099102686032104166419661239511056138021294392893546199671963086769770903580375) (v := 325260510731277356806677427404262560248132190796152525250416920796931424057002065470112020045843109243367310375483261881877459113121194827411985358906622328174231360341596844873648571650226039087432399929751103478459138877459752984774230262853958500383301273888535565873181085733226843655274244514369151399604375705047817657375327507570581349658874925334021643157120834607870312854869135875160157036500185725549513874090369904671453605371173970621284687649867066012864021831500344082203481691036196619487771484673948157267230495212095278917277013108621907397527763766797903472512472721557942758486437356768451469003364402424034448688409701939253505966168310709804999041971960679007154015179808606957629860686899779084142789711832436746912362932270681345298116660998001447308284748402751049694895093923050253132208352248568818894658867105930147308258679655601175638898975338298982747687828044055129552729803538401544415256391761695228726870036078800447992003253507644107508020440798137103028468630703517651537722640392254616914766753699913374412210905942100543176367472059891550193765540156565565645297817100129912798061791236222686972360408765982331692618816137093079704964328576269435865804878722814987495814386778140881)
      (by decide +kernel) extra65 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4030) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop10 : Nat.Coprime 5028839589812497560775822322719972385308512171185775934350106158432320246374215761898899722558824762088710451731206429546805840779779710788962576581131786687288952318145384602003819050622397726553138454124837577611529449963125408030538490855319929701999971317964977940793163348287676977486645716839745593300170129047993368485283 1853547763 := coprime_of_bezout (u := 1523627141) (v := 4133735660726876227032699295750390042161842474381107365464990145613382361477113971418689206622832182491337879782511195386561888596661413013285217896110605213778851762656830313088890006219461051283984704868587697389495446460000027990661388482572244960368576313440799786964407857396842553735422343809565555547697514895382379100954) (by decide +kernel)
  have product10 : 9321194372182792443218982010763068890210366799759668040533874128774750779566536486347046212910230273678536465361097154777699069972694858565668548912673011222417618103912041937818824118737929063748855482272370814720189294987771532543466855410274212348459303462478146574501514369912213542086973530821841873950638130216329427794731003071929 ∣ p-1 := cop10.mul_dvd_of_dvd_of_dvd product9 factor10
  have factor11 : 295151539 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 6047288070975141412155390913739763074537093133544724836151063184293419778411113746215505168483223219759565518151082669545200678768313536217476127861677968024297376810178583628361108513677207814866399893923819288391315139494409960456000791310742560027163163473300589705435642580536682672060514392960906970072599852162092871567637706805787374196026360057574838918707763954105198017555030795931878369737283677203072967719885689398101536472992091462617987464141241148915663479800724069839598235522427470261605255262339033844230116909765832251364056999644134009794682889702885717469285652965102172001906296104536285983353318405319836814135237170588392585549987053114161024666062642391413748072339019664504293754088108108782801234514974966729930733616287656393847004980672639134496960084193347167994718694072203817894011036548910671540883059144464912214718377496629457217924554552988903329408298460261622493141316469783065191315246202720782427597400800949270461942786368750666183950891716837351553787168590119356967440258453734019625630729260422292836935576587879412534251312786208796209611562941696987908125993970284086692799744568250566764790718899359107799117681357907038520235639989642309044177061756239924197887031687907288) (u := 12229426217292008001330560424785298314262649339644146188524913868635803670933731424367534444728314228254036942245798080519668054233971737997381011927085808304918929864722838812318616234477606436337364510730188469575699491790307741962488252001050110097052843300302557883486468520757855604598697540930722218415040684556881947807714674298516976176742807225552930950844195961037372852057162500862639657695627266102857213857888988760296659237771742327697348360679838510930480662460493045899967962356117604069787771178983437480183255858030098943843858510621842003064454005241720834728925394121374356614411882604423391745188872614051450136075090824702054246916342102186930230394550101925313905256920470568289670451112432578889829852400032414819141762074986464596414747735654305252037782216514945414658773449377534714924719691335177810445023991490444573919710225895851629993858337553471672482623351127017145877696730410372524261873453314291008022264322245929176278953859177350361255080780885537285566469717261217105852300545287598830388920632985658332509883937997620677437018600598583979963987574858089319985731344316121289141818286791786105136597886102614934987216264825744290493728790532969645440834491439146203095356640708376974) (v := 4866137122905917207939241348374714082242586420465631216498996879775737843399875671390423748944009240027332156187196308146765934518974217446108554456785356860037407179499959373756905752367759854302844910948624576043044346948824909202263701795405515129257739245481984618008330720896763060578387537766399329608354860848348562693747347026924028156021160639561511305186215739280746572244089556212215023001520976530069988932776723104140577549724464846360462509763958042771749233262097297254331991833141929448355419884806996316874645949676951572626600588383362253377904563259485930193689044995327546421867871333817801272121860205149096589275756484369774490176997182902199926626323761203831050388895199458203174642437765580508631147790666565017558368797545593670491886787623810455161904814758511526254878319596039372535009047602952416910801200245450015861019709345263934464677302229377818410208594749764778031227136674903757420570719648481118655845518207571636080716965350547104353153645388304689930974272464539482189292341641066137685734326543662330248403068742641452316055774172124652600445642567079498485570735127593202605406808861773806897557355041919336410018849479497947225761341003550390298536799488258027153444744970583403)
      (by decide +kernel) extra68 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4032) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop11 : Nat.Coprime 9321194372182792443218982010763068890210366799759668040533874128774750779566536486347046212910230273678536465361097154777699069972694858565668548912673011222417618103912041937818824118737929063748855482272370814720189294987771532543466855410274212348459303462478146574501514369912213542086973530821841873950638130216329427794731003071929 295151539 := coprime_of_bezout (u := 35627099) (v := 1125141057441679789008366142304529609433426904141437898744062948760015765067530860769790408529524394833469978371110167519348112760899840752346784792804836858564317022017176760886966240558427018092417215563326268072574208434906857047788646160237453413670264148372784576082716370680300105679182220333837770724227549355221420480738991250230) (by decide +kernel)
  have product11 : 2751164864267889978933652654490034347308611794703570852292687330740151876930512996844983177844576134120611229018948015961159083381309575483044404775472215866060831284083901098579768241815818500838303805081277463143347724786965754010592826769832910186660567695818453715331700124110205121843611509474330563911174854165432033544604231647693572048731 ∣ p-1 := cop11.mul_dvd_of_dvd_of_dvd product10 factor11
  have factor12 : 21737299 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 14187880948249096519735360253827848181740176665086689499946914468131651336598958840302392088526474915014999268741335470555904187547587911688841185561059395484225674041412533877831228000398773914058652471045938894925113929394644564836017554440126881200818568143473505177048783146238435278836222966542551639013777189380517578582472157598393908528224204867161122428655469445594030412592839912487417824179079018180509021219548410917475956277191157010212172066012486418747723844661196717215421549466549148395480447962959756019142116194219850003699831846679152920442036697400980873479758880773918532804591611641504711001804404179709249969889669387559181573368059291661342022670244066567622276175482208726589596977798565724441364934307290847877767390058406657562843165330344164037313837161797254944101037175041985377033445033855434999171589998243761256218316561678180406461179177942384363095913389038963652030720240076529220465171924173212506726394349324322139968143504713835246611624184154787803265858558916509814792512060445555539560366013673897416271633653354159584705893777758963992497425768982918635665277437874340753296365112622568418900070707487141483101145096066043440731456911397527854081285709005761425958817973532192445) (u := 13385810562281252105899310328277028979055572972678739706177908007442758344728107608676550835815042873410222149672700604135594430679035118991658325981489557913252815641826606170302546943101743186549397242795040098328285896793959493584742837603819669389003168906273167730885565318499345288169241717255434564867710029537966678183226446439889620815840571616041299658440508454755244948169734214110942486185065760859200937267949000110219709562953836996778338322127415028669261416638610949619992253075547971273063615949669716502873453136378378411963542799154458798512381747055511324644686751861585980635523162621636389552052781107648973603095489154868657054504302130960239692382743341511186852896411575497847877337123812146973795489321858241629929867828896267840116067387024521430767867227494464014868576147839200923629629975792089384637198298580254157263859099741844623987871479186276399611297827704391401923034041550942001405949732231709813046245619119587377421369717661693041457086790701184329002367127021844454156232763153466289253790031876581990142446617543455051847785573162485307581017692638164507095713652450162377393844790310890728455168915924311887550432688223243130031323160812471079573775845122673053392453129617790311) (v := 12496253143571346085945059685411733442597291946721004712105202093791593297720616964688000260400303559001982552350126769826175066844046349156544135180866793310000987143163777761075338207863506789638819238013349093245803989859302074529241741516951841187558933618312374061919936598658230153269978590735390520246922039622264554064231080511242186236265751104238625867879614951963623409681809781558760726805941577155869147955600854182204847437218346625789868472997809724388248160599088215053895481364045372508757341209136807440218204927957621634110559904760454929322022535700323797736695575837517846302227449350173125817307179564640599522663357951431265200574741098482271475730426244146713856308375633144613784692635806729805070709485557035125148528685966558099602129211296107868850326825263786947174094314055340529322529672105280543059322399048185019907522559937395589645989959605942543786714567369039082613816981374535980460191663725680653564960574928385159845814649538829243940397134691376568606447774846142520737682759511065966929826933777925215387211628424084551575890010972662177581999180700616410013820877788403349693953820773781363317096814646509190095408619300532114943690094642534367704953185943934251271557874350161377)
      (by decide +kernel) extra71 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4036) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop12 : Nat.Coprime 2751164864267889978933652654490034347308611794703570852292687330740151876930512996844983177844576134120611229018948015961159083381309575483044404775472215866060831284083901098579768241815818500838303805081277463143347724786965754010592826769832910186660567695818453715331700124110205121843611509474330563911174854165432033544604231647693572048731 21737299 := coprime_of_bezout (u := 7167277) (v := 907121011440996863710696218353318409369766925417349468648693435822237322310876636535575118875272410837775755289985139321773528149009789589745628117179240020383989596099083442433464506556079215602308988856965306140641661637351979586230088828994242156024904182124126805702099495914014829306617826289763578313827931208852360593994239283877276656714) (by decide +kernel)
  have product12 : 59802893252885540571184508912793569127717139856398135983970980021810572654249763235805455986777726955643828347942349688404487382025457253838005656881467422473108241810685699266256897623054749682453960463889447518308429354663985897688705442751062148767586571513746778127826049776120637684846014621284856292575817246275391577337092019991177836001308317569 ∣ p-1 := cop12.mul_dvd_of_dvd_of_dvd product11 factor12
  have factor13 : 292249 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 8865122942375576243113781367932835814388230838088574155634421828451044263087508875540071168219348305538640372554511262998051291690188193378990150021419398423171172310885981407414721024677667406980297534134788459747157449620880359632203367191163226296067122284669651262444215954352922188540328536421982864404998525050512156196351988402011654416002884181876056880778577610153332415924304005999980942058777078819690812233480470000211710455459436844926086923850017460482263737016093822513498332662156810033525917370194851845075919645575053584952570186303343670806863771754404290065245497615250326811822100585437982500788506064337546675362622583462886488381378809194100659060893402152727528426789411233870927974509617773254878750696550983740209639315783307841211575351141267694422769728896392847952827601051188484941047663202593256805178096512252384889807473424883718103202022998811193148928210405324684160109180027307248453521507268393006562276757066152939860811666661341053288278539199859375095039793128888330299376735491513604796651149777208987669824457383507717951401985056693935039097106959688334042397908312141776399139515613485842018567847447162527974524683472027598097475542748430919566510717790545523865972728617222695) (u := 5478514252465469329947488092635737999108278064364550616956561365727939991810688084150530694224088042568172837723548251664466735886809064256085503661993391625924792498186400893214012648840918484262264430187252195894214294840153177102123246025688752959474706094356832333334734241481249457188586384741555785231393575218886412062121548300432963937172194806510119804230055941919781857188451972510399116966434162919002219812905824267374488853047348702032476011474055288456933257619884278934519016487213635810938392517293263629150730942138301374927012658299054384405837551720101109344753672395430750614981144795682893113055891636749262322358859874694013663382141200450646726357751694800965719091582372822389289581720506508089668912710217248974448499129770946063692255765833294551268483918140362858372678755388573275868961832117060901821971989900742045709272592075521245027789102368571810308429635719362032844780355229952872131247088241608417690142274406308823793913128199219935098042796127700451235583773604594051283930062545583747286610957770743166704447571239542983685586495683970129798321562286615317938077687246803985267677424532380919858807428023369514427073389387826695051951691665257148188466035825732367931164294304106637) (v := 3195693820458362188151394922622428268091154776822758916653399471123082817473546993489407932679341934091639867428555671828757926035285277791341557948517760312552974010543678650198664709725075358762434706496144693481395063738683637046536081144624692976159596662344213995685325972418228257993430541573334920852737169736211102163713423704208685653207705315168438772929955311237907852089961755928030361236032601416570874411960338533334561474998305433032527885959830527318659780600699381264024112124403083375694662847885013699595336856324780897304393245130540715086176231620677578150265278170655615423605281684696624534147395181658915999657359426500444848609292445237392184932001014079034223206882484805869581930209994166673674995095812455210276361798682140733797667176968674691497505633732846655822670606833706811567806996016210227808023177641070453150735826037196040105272571406164473770729870179258503687474991240865504962512277334588606116334563953298341683142879678330547128183446219359276814982762728560844191712017557497323262542668208934761464363273205237497356647139621584439379328699535059497889195857071392349948654540412138144745393984052714055872238364797383787698087147713204433666785203725210830004707936875907663)
      (by decide +kernel) extra73 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4042) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop13 : Nat.Coprime 59802893252885540571184508912793569127717139856398135983970980021810572654249763235805455986777726955643828347942349688404487382025457253838005656881467422473108241810685699266256897623054749682453960463889447518308429354663985897688705442751062148767586571513746778127826049776120637684846014621284856292575817246275391577337092019991177836001308317569 292249 := coprime_of_bezout (u := 83060) (v := 16996562224625825921876842385420083051603891327164264633338795344420635022402079508795585867742089796494689058234900941043003472898228837408459053275031511179221727242165256959152291082504739138969255518857746342573278752701944809604220627187443659607511884146504547120083325159041023805396459780679900234599082906958224063773080021421689145414590533611) (by decide +kernel)
  have product13 : 17477335750262546346388101545255007784006206405892498843179534940394118047631839055900908706679803925059953190857803754086523032909557856976903315217951972750343410560931084924864312073440127539947487491611227147778120170471195214613626476938555161915178407938320982161079035221021480242758562927055877966648990014406736913085187805750401731393546354501222681 ∣ p-1 := cop13.mul_dvd_of_dvd_of_dvd product12 factor13
  have factor14 : 174907 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 4626167371403728734213114448956798378647031053915459656559422256545970910917373284704857259781150675644407967596545347447120656374027201260271706031299715498522941408076519464576775661288155822615730031085332462621311903999979041331781470551485020719573809165245212923250946653797335850613605303415513686422716769512301701118473460134936644150109374004775924241631028491461115895313163742969390635363918687108728244722271327567602735866405038661202986700077212588816712395506037409344007201633005979535412833203979725294226315493397529524040686570142952613469116437169168534864301540987443883298130214604288636028885539123591885968517368218243465302039906896766282687644191524440488979065952396052907122196438562458669442401307174234834354607104764037653030383940580087713618769509891996666763659476880501137274986221710729373416538871431190231932494107265363922063139767586776602847153541572818199009367911701667608004652766178820986517519699263686977815181497917222949524137931198872521379331140450800031573212940570637286429822548669440463552875431018400888082824354732366468795537354728164257506037687590037673419442340275199660531821387287035104606842488331468402989092752255450354542309078613326140811109206781833280) (u := 992771099313941265904708120282724823463670683008931010940592285203214298778593811714549887064388936809472893864495055924365108156661275755686926728279144040319481405830163957117887463347037683568989934376626235656971195662036789212913759530225564446223564672249725749119379530403447047786789573968155181381159854135778030441716513056961250891232120520555740210637471798543121895247006983830253026971015771350941715169778825485716022293310725554318871915375645401373955267796188091084625742231819706343200495413677789310544597281903496657187095906593896343604778221143828224221576660160313113663833038706322670399978567220022026314848322661484286551578043288137531994237468535194039634187212453704454854754644176370310503282772678129967870312889697178967259780177263245774450555708749629689721871209722809610222276151951285281436334013814334730269248300690222258122742804392094771147936775136458088975919824711194945532061591439609217913645185822533463819821938223517190360660499850416926460337035846803227603169733568666017984505473098466732012921227428352583561272844337809984016893552363144198346947078410902905343170396347266336834852597834599688694760824271687724151559770620466573674258751054654065264513973336685344) (v := 302195554502471445966259871255247748835201723307067994402816858427493321362812350482477019068070244650410012405841144763271063537682146718941159166820798356262285599049298978960589185516844853614068316776645118666977017782691293870094035576482581287498161026201161948898878632248433055156157715939078848381016697502485340123863292524028467736739500194671656459959389518516843670744879630129270724622408135156606368794465113270794300744298342263574665517830739907834069567961741523539590305889617023816732971786091945130818504033408171034954707797538497311281745233387973087349892502120023304475583518433340640607210237755270157206390722025918087533265332890943337916790298060290183948554764688843784391825040220868606613091444848443682840674653009229559480160676291233302815439967629685652850714449374820773239145294057123735886794419572077991954456119887125491107665627039054149643340920133738152130114597582012997863223978879877959502031902346158095964153011678015239209110639046936099043844358019079448877162611346845866848056028947687853030119832511153673568693989341322675863651587379102549186687243573994501355473631545823061858096665038900228645526134589044707494172809266889646498424459436986857319026307941281525)
      (by decide +kernel) extra75 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4043) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop14 : Nat.Coprime 17477335750262546346388101545255007784006206405892498843179534940394118047631839055900908706679803925059953190857803754086523032909557856976903315217951972750343410560931084924864312073440127539947487491611227147778120170471195214613626476938555161915178407938320982161079035221021480242758562927055877966648990014406736913085187805750401731393546354501222681 174907 := coprime_of_bezout (u := 130849) (v := 13074902122762976478234357110321899715445511626204940803576752030597002706664561787839125954709335039707786509805512434713690431676163538495147832236295846835230636443866006113726553942938631664110577568592666165788786304641812063765191849845535080822603895214721893319278420415623386532755779931291112282859197713042400351845745105654057963095325784217501224) (by decide +kernel)
  have product14 : 3056908364071171193807703676975917646477173543835439295164002917819514005357142073750460239159244465120461232753365881216011484117112036090259228154826325697844314910980773270953242231829192387629595194695244906736427664656605341402425566201891867705098109797267908026847850813403204044820171965882562447512674896449839133256990943540385515632851012226745355465667 ∣ p-1 := cop14.mul_dvd_of_dvd_of_dvd product13 factor14
  have factor15 : 165313 ^ 1 ∣ p-1 :=
    pocklington_step (a := 2) (r := 12068257435124840908713323876162945227787134877614297702526537269079216346425480527188002801356061944810281211266357088502757430346083285922427111646767543362075420159665559301683448901723537683300093216558355672921440780604658722223203895052030447655466996895295322437114060189471232114974475772117472953932964367001614343117464345989992260851427333399852201867197647973551933495245419638757853474090304748874371014246153375473046770037931231740286357477498429126613442418594310654091949478193356214742796062841326626302049327203771640053725607733984824153810084845467297072149609415093762572891477005191606332335598998191103287831976727644468493975722484741047913268793633882091626964075243124811698234210200004940092549531975711631065543489085362814668181989078094689260959734663293126555857591422628611125102936593252413673574439500346644372041985824823784945031204964104433408170313200825295523086445048571016875606330671506953189854252809330438069901141546630702078652584198550752642548610205872631562819355267565302069888320209283864242617562421730779063390787514233555891824457339486512568024157358076944824303594644641371628826217831167788502985963454075297029888655669116437596608184459443897492613649117317664174) (u := 1918366805516747173883206191207785939762205889185226890990151066466399828826058840592519957436984483738306366687950654452393838382555676244617103660885593553392962369396990563377770813923811165783703247014216996799948868551739389904920955484196496499420184465536081392991000272240173022068867447959556352599909116555197991229764587261396601610013965258493558346954171261617532529790246780746542302952485911603703917408138644861049474887132697188094936599750649582972294977351801012013997974165615776293073517840549380526356763856437757811851099494173921089376036234754220469797073393382986056324118226050865413808972633903703316983735950097511348029423135345429389171226352594441707675176047129458819819732657705023796399249567283327185735698083771524019363413140203986674645891780392037590477882501600135804396912883769002348180721344805456780624785525023309005346522719126307982994032245263948588404939864182949310276181839956200852155871044546089136497920083376525853928766814428539579151665024059413788409183579601830938268701295259252916903097974671330326780997805897439766890011443752947587530407974350714709907587015999883597653388744645723399165852674861507262343336466886678987704909236807569535736429705887092047) (v := 1523329389668050542466796984252568081027177660455215618234182630894684612118172660340351930762185798661025352731734780223251343404855375564290320850676416709369025678188725132417651278697357859121583814162059084288682652692980769078788145181048463711232907023679579470780748832220375262451404465857672677117345358308720305599412008531197313771688045566435951437143516833146154318429569742882734963170376681568308430606084263597006072841923184028681402734363744350450849318918860961739310338451015852842144060681589209155487993166640656046468502880966009070138590465388353617070748549307988204549317230156384959567056603450643301363450804580533570774940898614257220099245421185713237927567007526375946277372144971445638935141805745983609438374269975166558122690619193698318104925401133469014509481323735310226708016831234164948085923670608734529869497848855030613026331429229928814811304171937606520376008643246940642596377698744211176241154121220801174116552422660213839598548997941028735275329621790444373903335891729348035801788889300872475254590956378020217716927111283272888737708679890964330056419779824721522986933971612353006229057935644105065661830760578455291763974746109919861021337524673723788980175324293988470)
      (by decide +kernel) extra77 (by decide +kernel) (by decide +kernel) fermat (evalModPow (d := 4043) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop15 : Nat.Coprime 3056908364071171193807703676975917646477173543835439295164002917819514005357142073750460239159244465120461232753365881216011484117112036090259228154826325697844314910980773270953242231829192387629595194695244906736427664656605341402425566201891867705098109797267908026847850813403204044820171965882562447512674896449839133256990943540385515632851012226745355465667 165313 := coprime_of_bezout (u := 134703) (v := 2490879285751749549760025578143806202376187643290395669889704288465166049031976364595695714163240079032631973502245100490828881848537880248172792279733418124870534993943870729568845694858164222964130839746623524297042674878797851971296456080849299543773512573248195937043584280231148151986907407888543607382963509079640928221715479531074689300248195241628181796300) (by decide +kernel)
  have product15 : 505346692389697523561932917951919873892080990052067976201446814353497318767605227637909833516132180262458807770157173921462506473852142022189023783958804380087737230878964571741093333070379281176211270420655021267319066527377398803259177625533350325932883824915749679642298761516123870261357088195944045885662825156812256636112943849491750745813499384239954948095808771 ∣ p-1 := cop15.mul_dvd_of_dvd_of_dvd product14 factor15
  exact product15

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249019 (totient recurrence and finite witness reflection).
private def eList : List ℕ := [784, 1110, 2008, 4060]
private def eVal (i : ℕ) := eList.getD i 0

private def SMALL_PRIMES : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
private lemma small_primes_prime : ∀ p ∈ SMALL_PRIMES, p.Prime := by
  intro p hp
  exact (List.all_eq_true.mp (show (SMALL_PRIMES.all (fun q => decide q.Prime)) = true by decide +kernel) p hp |> of_decide_eq_true)

private lemma prime_le_136_mem (p : ℕ) (hp : p.Prime) (hle : p ≤ 136) : p ∈ SMALL_PRIMES := by
  have h : ∀ x : Fin 137, x.val.Prime → x.val ∈ SMALL_PRIMES := by decide +kernel
  exact h ⟨p,by omega⟩ hp

private def phiChunks : Array ℕ := #[
  35233552282830941600392645986454794407931845693222041241783187118953026022192418585183760787359542791891530901496439209714072246917854213842469449337879246286337390971188372689349883917440127997371697041091644246689473544923589780189737877825177589041349029915219734237644096054365063494821906290483847514251065391934581176688378494823363640187953483666489591439939204023405160032969072541262847274058981294565898203606545024279590022642416491691960260023153903194075440592605844819239571592889631491686591199063766532086136973974909527730721602224379427243146948689783515578753901356350863906050752843466381118669667432788197764365351950881986244735615319423514292656427060655161776149880698163263583046946640608380235464612461396105188434330471516084532685990828150172720883359245930655841222279497583496556949685753609846214600022091119851902359471124892248184727767739132374480838221019859377889591247507439268442606628281250004449437571803363432063743545027078031782959270951681027611064898377313287189657942090479151223557612537525893239113210430248637169908932537957455084413393133655182358762096863167736630439262345568047841613332542518013755392,
  118910741970329295615770258820459797273107367270619942949274970553623207695610611712998653790448443665133808314728375577914860464861276045712834240819913657505915336040035706497005287525610699809884854435501850414157304178698463223966256532866719019560774566933134896687477830457085596218743212591929638042096822368545625446278358072937287387807316524613078978553420889890664039960222925945855610492833172339986789087175010714683047185729966457918064092425727077243354939729597743292021561156391525924523873102104247487176930972771241951355008647944325914797769033277223712618702271467735831084326636687607599343624634165706237175683108986962938667405624072544323413688407203382384482461561972201954474763361830576032115332384127947788440748342683145148237873136992678545184496791773374644027873566409306937293735692708349735056300830517168140949914734546754484127106236842378864317345749018561346319790811602871164409301642800938458715159672795683670269790338125943437485370417858728973849109413882138638521649701448343941433498148273485376493305045826602754191656382711604081949195210111122743757753871753989369577881812295089698762125318393374105927808,
  191579894055085119725049281210324686013838257430405848045406393876773820997286554531539217506077187510982681558284628566508503922823499659276259588943100867589225906929807314026105734870489166828966571422777745641535036052967772816834121902206308577663299775471446041235821851804805329480100471398605917693843107074584822343733593883193790322380192523323518879598596447934889378422611945767592738690472982234269114829757551811698908535656946998103458916187751839535066535963089611788237137559399879089599992425431249242762578916035809065612212914919738406472769266758912658451495082237719780464170552753788003260878672075309637643675715949515864103284393780750067590713710621376428553152004375091592014267046102794392767017113749428292127282468056393731559065204037291345593557275459234949132462251272794593612305139968360332198194399622901910557199590890565313782515214284430437137445390320642272999364141313817908558396476268309729895780167020359205337628193035215508329195033549564106107799346651201821169723376724958893039734223754443159954691143768005769646108471925966339338467523063558120453256457766643068029378781835568708848521458076516268245248,
  165155943860018775135732641921494610547404787029904363597973702383815716828802637176588275486834291073729212910456335548806284593384759174602877837531658966370488510337184621176409274921804231853425317223515571845827200137238817157656268801284584113958076035234635447902568549116337608003751195922563982840071039936698761354764047364971553783485393203064337407220849993543211058245562415207743718363359086660665182994594151426269702500717059900155276624472315605151329227823376247072752086212462836096765059049863306199637645853428296103611516122869381855125181437179630276765327577884023843198601686497852684685675129205768326708772220507679316304679710178859756581235397400491095691471649767322013632470829790412980091570685475742039850545643839892290965145021632155940037521345495477976352022169448683414711668197566887972976607503178389858399603804497678443284894926900067654944643585851123891609013789462604565711379390552256902642174297586243771120935165455990234888018243823068603222306505775835706971667862211662328369300779939049692371127419315601082895676079329686252753026514104701888299628563282712071314378502709948785487451069144010781098240,
  351777958807426666531021927344766803436471398611223587614188172193371293423370912153777397022826430181706839504544269298117708474947264162600987491309969264765438623280183527409716132465148388094977204920783333126235249035587195717836888982954255595177158409140534422916821050311955818285240648413256049323933723157199344254374356060916697665229790377652459590202234156295133381574443266331221312920295614865001514520979184972990072434184861770920295505751086399523544756891695289830263127907282174168504093088622155837522704925477380662754922497373476614725644489078383521606498792463514871165540021554760811134645722415250387162841855939338022778928617272950275247584705939216039248877766008283653295305161832242298718421261570922721980776836541270427364419280327821284991233584122825211506016319634051862922418062257305691448412902151956536157715950057142188068993846732652414060632718988974193036345309007269663813609213168734105741165370626379378350690039202384296637259753597581850703723151475612093547479359043033663679348389629434390565340760140293292488555069417058552041075908324177559830376115395741673444696924478853265200720069285227449549312,
  336916568795484575180021505111349492155624947334777964652336833456736798981036437849953366151511780531775001387275275775859548055145271357755788807946783512370069767151354151612808109165950769473681973734955309840146714197811057871589198238890948431966167401021941294534266505190405832404103838803746958977188539889426668228781137382119977159047069115325850190103658082626757851501868070349411237775251647533307366820808972594153853115041514084977723027562969625172305766579151880414476679186601344742625405272783936939684040378938521401771485665306847519552095305494297841829263518392800023271158885253733278759269265047152539214261065784459561626412413364752173666819069459160099343137051407037257265556538438217270380138501571674582821001449942477052333915237023880028882692527158908558575826703085968401549123969375261785336870710576278336466972629576789821717197036040738689188603716675991479784736940518204644341873143570792079588947542271605981631523546319112707142000962023740253447287538103681839628318959257842655313607788156349404863635983428907662402582766400393760824851876631766188809005914885743645142865083926346135183952924322954390012416,
  327007564547838666290748238687375282482703403287111844054857173572515195182149904055017746587382404006761685623606712302229696229617498114919383031031894245725537576763704915982430251465513033212123312912248741880239644927134273307361158790649186918334953905824489677136616679657991072145814466760357905497044727078577388502051164913155809732450878505050786860482108370388224784252581058845188725454184567191761212621092749314473092041882853046246225107218601313171155113015389292818164883960808666029786693593550222840745578128378087044437156147380817241141361756170291739739592201185914289590709134838709042129074143079601819126445212027782022975124186501578071475139204084604099277279507613698000635482161066266188339190463945230294330003086312282574145112780090969461558942818193589477050854480117989547551747202845753224336793995199971448713351359636738746068821218805350330439693589733791190118338654369136937260310805022078904417775767374819719562680181236470697330417870139090222500455869918866731488746845924432512167365802920968164074306359806162139721113946516493483642460902771376169104132869966043810826069893486225124854846489928563498156544,
  532896509437260152051100641835825391489837841666464298088726753455491039929763787820430545669126389550608578616182077146047431134752256933887338810900591673547445171855788465466947101749608010496665721302288694555380274478155708646456789375927206580282560772309447399775022424146558812553177714170984541474592556553646578638601742074744210209587866559256462920439838606336672618394722421006340379893580291395014865495284991372372700214540111960945881846443924617135662063002593373373829273205377881278338939011666625220445563473660822113679651464483554547621919724083902058531551585973280741605879754536431458549512108007355365120876982148300232140004688281973898887490371773634032221971786494161746547869060534572014726172844455291246197326986666933181116810567319314668145028522285924010995574956533796107169012827546313883883989034246919905685040096224683855565815545360016912699715702070560678019970070760604093122072254636794653093865348818078427775414137377657531623443297985000294524527380244471893905207297520885205376666477491922457770346958109586189722236815346008407476125095879549964623934549550380666667299899541896455086247174512116096434944,
  531800113988592215807390439834462594846323150795088573278191613832445373645113049497642285844189788338162337168963819356374713689482361618461536969569026101345397079437233744397037507520843469662210268662445052325864566158194861367331257704945819990254099040997734081634902647221230365515563025356465494173261522629832171864665655793839778059453731864881095978694224901523894984966071133394532854561959277749064939776288664481407035158014261347772707217136323572023539968868583591529967426792425967217978101176723655437586752901996033239927689794339691552029411470374248141039952080379638231261573408807900558366685982971382727648417774540209475468979933211712597321089389504331529454136890866968384158982290606557991892387512259006476010307668101949219876535204220227553932632124568233933359084433543821089961309087263250741292925087080456548198700762293897752258576287876590424377314219142084049621915452463810944249972813446150297685819356877214067849495761202249224903589534691540169125018749783561503804775926360417942215434367629067339140193731642351106012511071495684201602427690499782164561554788395863653062070191997767772572158642573920099238912,
  469043309887236620783482115523566662539567523881815055807716892950708439274842921206557244524382650275949270266151988984221774543722244644709804970271684373755334639200631919131980617370857009228804558825890019398661113254728056837970931968457014043619905557520291401655924161403424208737551889044047593095302809261853958911707672688177154714297399245353207277498366763992937864608049498239468592653616462849919564053815184094224136604750811702044275516410235444115802135439256290717268126519768983433624178667191442912704208400819144053982710074589567799628297086314856239560160239464814421037612369193762939596893226003935241683664953074781932096102367600312191224348908806205460913440180079606033137735416732632381318493097661609567022042680064254698365007484491373037170340823562602001430763434357372485376887521735050261993942258825899059322235365073468786574896349866703772889353980235295040256144377655612062457397756025641777484822326223412717257788469913789866561643726946399658298898204839204213506004023016733997904171693031352027403408944410119221166270828845060406407045731289633882031697733121485909148339353251583639615977007478484659340032,
  618777326200562325917435144285939297302381929973390387087506056211255832740150770596530341439659706820086697836532288811721642969473887144611456157606733046219724883200770906618223956172619167710034748807227902731155965047216849237007144359637571860157754349993066361815466377719332430919912520904521089587194272263470352963353727741605189501300878461372688311502915805990371402164623159283558338799100909627251506248166620441859001373477741790224399720241398773924494613955502718236734429135436418758618220917805119593168871749558421846601704907713891597988482955566560645282286294480633624068407966629825874968207289174528041849567313616988396235409507715115768103521353131659185764057581380716186980055441375272645307276677757337190202567974908915254740313698353247891043884359036360889368631587413939830252484283482382502453886987493115391972608961251080339454601166800891844631212445881735539037505255654528349788309997226419224976095820945607805659698732159876344404274686624163024256244997541260517689781068694155978012350529006503493335631013822387160929549757465885113789565985523365636476974718507751651977943067193656135817472013928549959861248,
  812559670797136862471929197143267332736712106983895376711735889604278798262390349066489072234516383854988230835734055538187552288041994074985408646632945917730656764921536773053907803997800872363962387839912955155473663571581382034887278240138011793262577772809346246503488337146668287330162324309578636238298576023458341308700997627675733426439662037704030810049577273443255427205129089801834584967675888181912922582833821729363189496258952692458975017663338081844036650695695690925046898329897636930108080505691606822369177267341423627517561166991596679024832379335860660050836705150460928834127567279701279331268626608144894468187092723367364347905894671197953672043919647238502286790058180221909409917854194114632139646073604752287227781121147147122581946438808525081289778627225458676850125258707630883100586321109149665051994576968465369421540010676696599360524051968688915236579381343451485527194310440240794269249529280783809938876767083027600560952764003204486263007605389372175009309624716597592019230112836952288103994244769387838788264439466362813497932693969352318840062601469572562629351636327484467297834062345019619361187856549554273387776,
  609976510681723767655667112457734339984859696174350292789850162435599598899780649664041391609215701822524586156224570742469210063889073544286172523219141329697057437824441939091682736191173744983417425058120241233824880516617717288481053825837168342079580757251055046704062962104731842286396591140376587174892209580803613019692792730882374533878903205137124661832193540379952624558003299194656485033299819932642057983844207318021824141116041927262496434296887667643040803468853980930669857918714449773500390626482590710167443365160925965338782767569639844086922457739280442480806071552461213777295143309763373746070372903922046646869222141399859527790472729917695074481634780408377951064943007912010246442502881388425018434816295676639469882730222072901074805529322529775341763490967708536531890985809309598280234575312500421922445152431249379926184594661144733096287906740030657424697173781590468566838015455568129440428749989083657686356327394305689534664527574051469674042238797376562565800863412720485605197617632488542705214082215127468916390150999353378466027350524740439944457696063134045147662632556631267944548920054629785383366953735766600188928,
  985969299352193617916847755786363002207336402243300843692713084813633745703014921226405291121425670337677642694047468325924839342470751604403644890959929747316412883358294216519165714071008915405806946709916209136179807560028399523491498659028136920688670986710864217145505107961514322043833472338317422488542243665297010023104064958692802552977256460273539808472840281662849650357443347404700386676436030936905554704026206296499556679239586940277963786772126608725847873178464098296094628973084257035316278137494873321094269879522389452545005576396138304528309287873696162087198095047306965442008632520291756047523610096202040133294098038726866280859868746649270726414031067990508718922131497859584143973592799046170539405475395616788677126076679990132531665870161330948354124095790902142690429784365023696499969923249690935075644199363613255724834044616670420608360088141640988678523019263156541681905735781202069472237737749110206934521525108274516444644055303612154743658251199034402250056204885052677892756047017306784427326442351184264772559146477359369576776464152891290029539466103890422168988822015011982692711414550204929673040273758432228541952,
  957898546429539660361313005771157171317135761924443768730173456303520643474928233276247000767067643400642007625340602578663879105647983418453645404452238262108468605046338917416187924973242282462772069602007698524863812577388629519527069551308733071953146855786884150594666489221795188332625996154823679746204975458155241034131245021616797810452331289512563867839089716594777270836567419661674197903346359564851797904417344517783447477318215905025807900838096186090377213083390897533489346557467204087267671747388743302724270047418617589857553975884725594781239863504794129980908764848186048765695943439680203233553372897478949950725537378958602820297926819297470922867742213220879121570258534827508121464265938589134082754175635511843561587911328084339649291296266875449432691462324828283941326049271933430757284647914087765740238327022226230176841313233500769535418116490435361710270812365387046489914554009026173679189619230279725628172293605128567079401273612682476555023793440512826623156671607423605943123836071041147042824564172934034594724942553293492452926448256478029122888360558787711166384196894703716802678759275994662814692853976554117006848,
  475654930124906101703570588373099039874614094079872879291555156207348729163753699722305070112625803953685511909214664122811345150477699262808705797044666865904824453346401418146420876102209210140686681780754403783898587127223326048335714782107515112547294018949465902895672518980513199683339837283989107861165974310066790563098026896814287866417392995989476943480103206434787023193622298226838393802160794634143707573360170272327499366920005135119334663856927739611208920770950859093790658280250423354035473917601030742419396030541788844383638037149204868078558794480376464092578548618667142679654075725080753375037614342722850151892942907725766414824210295461490964142454395161842712139370149064672269975368135231125726435463319241417909124728575452554250144182921433134886927909287673146313088592216132316141614016506704922855425025563126292191275324937821241522760247642861622925475827864083806465274876832962575288883526466706821416538468524756612903968322243846720419438231053341670363927224033610690270618316302933620184853504296317043598712488361735208806733666036021905457298668115002628726471999470017830201577162056173976635538583816633002886144,
  1129651242187804277389463186564731837756668080790559351251479362116760304316927593216341184655111458805842724316342320618398369864116580995610631416997941492353208302394309957606322342517635705697099483664239778834823301205938605179771139192409512037374965386881292774470296798277297449414335728033695431140592980144184960830369005670116123903010074209353927175106855052401858485414107859909012202216595628107763787323378960014519997187907682944215214834957065572298753573095330536403987752354429669106854496859588348664583616048544160663267302102711694892815509074598151158560088945858957648124886031337127139842460548954896581707338152171673396736137926850171289399753363867440914933883647656579848289792945360832912520878502970585983324600072916889177144030512550463120334597148596066942300986100222811938310964195266701116051909480074890431742749303706713936198442910198976653938565230602224723749058849014715569963265287581299591544644155087907938324544869052161714653901904936156181695881302822674715693400413009309072337096885921836451113160346908894953325384584466164828309250208615015699245621202840442760621222951794302514794097545027392794265600,
  1189112895881463929602804905179766069994914981441612861304623650997935638176725370653503123016482307247402182483985468482360876409692634684115792338237981200763237960899908520355061047794962999348587348355751219001106861702796158885482443061087130571761621119188451008890422865106068315366010365655721424023706327788125993212861097056091846549949805329754396443684054744747743078589505517450619064003163534026650734605683594310459010144102060833274308148758553129150699710505044800289414656167896641750467300686138751975628287164663074203092643319500064663739101605658487036683194892555913022193264789467657725702486592001398475634093851030628680266303726654183760195590507320472505005827601252309930316555440900575489814128273426769305583582138398560385139176237763492385540525507645932296148530927442669242323528950631610395625356866402032129027466861565709941611287580530306434341639915643794355577613778370561761328205478158361013727840569817135035275450186454319411713526389180196922731799235118612931370318487473404503614932348235214059155668826739531823232545052485807645296481772572641940510612922878788671503611245372290734942929078863347491407872,
  891838629124502020389506999477804889121705089464639331437611897634192042013734626886109292355356690045809445962173191237004344427900555042453730613643708466999418897133214724749630915634845088031254127958852115156044786604783792280045466407404434748734877353996164089898793581731513370947763008664156713199848246161807026830212084915392927630834197808703618127308170205513466272091009406881401359522327699181130360502259800658361193685888815352037217210928279557127398267545474125647625853824641980031744059073093958597844337374764509862887042308255981988084766709043306256991880546164477286690744467217689535842223914173709502399493796253803995370237013754526699094095532243558854434011060491303013126009039641044172999457902268964467871938223673730319371131835194856969330840138760723329227762160716126376815149711117376524655498982229253671076933423234858879847919160333195389691150825599141346293631789996261466838243928106971257111956304933262653337628620602284257619027333246033446776710203330657795503968453105891533404982135201467783176146464326037076803255336385640995960261935167273814115657808797335617610391174083304396781697087309924023272960,
  1408763559704483514348383371818491349069772907207571600583530845838284401223715645322555222002598383987396224061641380936935323674555865381245978808536912185095199174211166245564883263006672375373018292669131251972130940446502208491849907150032712839208606079780477096101258232555955762213996958075252200457699500602985071459184795658692977394217912550698938692113888187653091758521077663355414302554595917173000712933252827897237483187478427887710304054347438346752718185731886987081043831927727716628382164356718678054631412871708001754682139628058981567148100397169731107503945584527768515340375726561056698894115727180227715517841555214379805569147645087820461008920183804775819306422594215712650554909682604717969533835647572760496801500278962144632071240754689300749938022018198419410559395787518758943670237390120702781733883961088346461160106818763236568924388980004239518116800728112554438440818871592819743927887394268670388284343562531016042827948663041645831951435700222261494174821903339081878591836453002639965564681440327736080751617813021140130652685837769626874008112555414240034443550116366030539905827122050814946825847778332223701780736,
  1156088766876012375497879043162279340818927393664437200531739576212408721914824667797300128363613377058403343492120868285447308367970999815626880150329334465176754191170284243313787310950216110450199776966467076051546690872002070511570165571194706174445995173944655562428378381618144014772792705810218937125426566809549904291066630873492844334244162758844389281649450651248094882709091154251789888090718423539491388607701259914375158410405328053584646112968212879133543296249029456710049756962119852795558877767898282066889357266162183427215309290114557857211132994442554291440334217418912279580942774108140546050326365108132989923007453190405794416914384237548643134504108725272487606674376842650857627241915653379825424574121299792486630508442928366660310956080891294314488221561739412585880284541277599749114358660187651696444908277309361003597074708514310923551958383686167373111285313054887828654819422589025574877625994887436064733898121072653962336653726292873115259992601688286299228970980758707908540705545921375747957754279837250079012302282106438824824415664567019040745471735336126761057303436257649439789670316286936545217561744928890243516416,
  1032771359699019073061081070338861842691210124980997115172669079401508365465613281997676531194165076510834658539937665836977047642939700901035048358870868539893612720228131636426724987893219652770158496299615384524512470905128830400212971091472283605364877951352280877520356396371487549761225297695235537770930609264705446584157751171070930580365091495190932639835619849843762552608715585652277654576604313032068151779377163336714822021418539952146067437449238594187867582243124428369221478915686824948398794860716978586187554953596271210331987409344841720352806300373709432937870455003386815277704750631008288590700874412450621900424242567147294775415560450972201213015683863749741959044038856105105291890811649461463575311610529868531978790220679480535173644101383433824275657415752702001918515474369962745223213283071602919852413387031423312947155105161804820223882092412994575165894315879733374128889162035906388810513427789937983401537024795584462958420153577452531720026926062936407780876197667243993887996064021903259960235580269156762236342176526128140400043183556930231812728800375885825146689290730629202717818233542768122276612177439373864338944,
  1341053126724240310450321903791682531508273104904983250360643433866860711081444331996134008655475136529535593160945838220433837936790413179848401119169502108848835153584096525851046430141712628183261571471660926858465663477837198123573173634980254715394058336533590021494566619223215258559276771498155490162361774659486038141735501440122328583556166380544019910561142152315387028426395561607019977486551631994413507739578687121377286409590921580468317366044646370924790751768679592631770578588624378970230734717554717569423061191861501899174729914972060877333263141325928023941147304086006932714681443530168975360172359347313300690163663759547318231205589927886217659298379946629215488479760651553422905548520846597811449140938059566486173463412549016844482634449145299563706583639140472901781842125172429804534535861466378894304700691196979157586374341834422631192822857260386398667658972509823283935394887494439288841607425849576180474097127142544643290182601129155135443728037025199830004005362160300129248299737359140123181358591340299325137560962451396286298942304383908425689467603406358030263702744630514254397347557756096798424167596511030833449472,
  1690633993494400771393541801486287461545504459037712629009974098199278733856471494073187187200198561018789049242773665437017737458504294127848258913883462356520409776555815042907648601622331203949625361082051989427935013149623645575535436342056497457993685439402350321680645628931739466553742596456587914589501827212185127691562321860882638889624414412945214679476137303212295325128550326407986687159670396783385646233615550845324221427051191254907056526867346867455793042210649574500055201831998602314696812242870641617458511834081579210214524764439367244349245918864153700190116683513088198954014919210005717891857623533070252252691980569413885101987214288329774779220230122591177667178283450035360774149512399830789859181775725148474717426165174224366664400996693863371450148469166615157023002361671865770407131995115698781648058993015066572878413236760814028234390654687895288232055449909977583166612958719465093796835038369582688356469316253450649653142346259239651295894153232217686114120910539521147721009199972750471425371789261882124456540404086608708405370839654536925274035494835495905447822791716904397043264200394572093685457623880700883634944,
  1159392233901317104410517720476120472700272986861750788690973480730315662062361660758923811801292410458455613013286436953000481716340177035323066506009954228540224695358038412053732928241323003057799816299799534712272638879897275774109550950918607952285228270979590604816659178305938351653053030336397836098832449275979868526161989539657524219467882541747666717279276676303449400154019623035544947291475846733305412077186227257525712381330325326669943543640989361278223151870091637021968330272125830806310801941626638479310609825231149663977098503042562426373642412802028291859401755329335874409369124606964610245085722183603010798771724440011963864738437417849631717711774117608182465673835582106857960495375584825182106255050677691727146250160641049852825794102289957484842382980860790942894391853282621546849795266855533335556652210543333665969790716929961793392673662559176848228244973867465052876348368480719856018605662643072651385257364045349446340775868714617950845953408033047113130465583517391178081152174661034637232371846673480515870774004365622306782677820712204614449881344832849596329610711492474238966773254726255523251794972247185868457984,
  1332247288710569553285043775185794189946877774541252875111380278101737575682694943033521756646350502472999540119464011256323303335134818525568229693594156473073938078179229223272071124036887765954876999685068634522571548238372089056408999627859530885177151535998767929647239313743136620582344752586351925417989477945544830054666473088879171812249892650718063738721136968868728175433977107184469605351165212949323874348022508902892024535435891514501640575412638947057364624440374508849050634757132751247861950960330533978766989406835260285567956698820080236447287595563891169866451606738804529254584460527884133154069174293870774825546577613292657082978409012951947550985735699823101053435799873193456737432289095364509356097068999994791593411376365020212250384757812579931313556085599961084066443556004684746737115607964865996211813533987509156237748431561480367002718093501893920579749949495306761321234415240819176433510484306986125817689952365311678488058345892344642102455786275313564931604822151940621446591480597562300502327422198029845886034701994709332650459552534663584454749294722034235697548497117673267260148356489559293501125741929927286458880,
  1902027343574059378712068216907648292340177779299403138256171650817400377277674813814006411273856533245657135106672342751682792715882139580783812622948853363431378757153247176021142242010610003124988029272381241058393020028537217105177852023573118204992212718861342074819489707752806457498619976546379004221461016295809798297042506192587751329884708441030759923716307348837668213052303878552090909742818256268279709637739313050845159561024605274694374266351459731059546231080450131900459143925411219830526024604065028820299134565170829765887881765312163468584085954091465009081002113227253833733755639867063741320239806258819937244715955802723767840714802918721938493048360256443017617921221205072355386648091740871704044522256957005666479390809401238706340030652530493505513046740480077591245638324958838245301610454637834651126839486553826424901097931579946414820005077473764851575900884946657963287010786643130495594217923515827919989730276783232116353338525088863792870175768351593709422395259918174832185616549964978694140675759919656516014978133471481524603544328095396237222791648261443207937133747965349091768131971707102775604777599492686770342912,
  1314642516076389655638973735179244307818601438718333200254054650060672990471256193115860054729346472027121095767229631995600242107678587756862952225703825802860464409645967450907827032411949186387482580290188546148606367236853055328179738240077855893690309382460695581809799528848004165942726678815460002874829324357276727352092881651570912274211319089442993425789477336189914380598181861368969275183794746133154374003541426962867728882919596378877614812890361072339160889774858808141387041797555600057522969332741341491098060664883080212350368435320359779113756615953422740213832747028589023037982418660035695061588304234304762368219415790466746061002439841961892198772747704839601619816797275419857027689552567848585431567513426244786015392421615382573858460829211640031100178642232875221407465323200469755532753552613736682929745001243474484084849661886067921920998363645564367854928330399109696348700609516437574847351750909001235270742278305091692473804704565906737495866972467656517979742416190111948510573772771290121106622987938119754852525315070480672703670537411688424004861158515317506560600106587724964416673308301937646719077480324419522005248,
  1882757155150136256754222988602830555807486180758891286915811847022165592241914888600225538794935656553525328202585520827726094045025719336268868212693875892205165184830537530446572620742312571423919731114994295309463308103629062884440030655746816224347379356691629650403075490293047382484490355163908508416655207756357389998490317291042090495777731780068914483909823523553318028728074497860938262495086189214843740579451399937596275632936635640507783828476987015552744321976547052557612372285289314781871160812917135274220016160974242023157290303249714084338156510846534525950704088177966137432763370488295975450975186758212484226783955596749560848740062184011351187943010339055674279857936167591999086738318569741863947125449694325497159838131338302247674893032911821727341081587037573783344803173204877771331829779228503867830221864928084498325172350412972769490970452761846245129293439922831468229431139713307984404714504375844634646946683340111565887602591376453150780608154620015227844847502589689756650342972418704697506562352763691797178461982609409748734529108496182304196167445501291646434529963444335388253240854122173002953502246840865160563712,
  1810098603400709278970235886334231597856448408876733039197090515003674100085855817216584008479952156062527495714907201026610958800711008318202168269368515968599406421867599920187291696070233100460909425025818750376201420734157657344493178344590358743685200568993017333631394796749860887083452311534358470888741979091832197847459997731925229562345252409243393209914957152454966787743571490992649386379992742379754256782439355745563636116171100099414910407925396146393864733174243293610093651048310272671115288075529264289229720301082974671209418940146936935884436276209710921829144524996563409649531178241745585084771263470178603169961245350434402399889304638890520683581205956008946248941793400073858089907471444490554066445364081489533970234983754187256802361854945173424072243892440254224116397615349165678404495587832886277883545914057456168139017488589246198321256497773727272921892676784979754585450909930400371835862844889842284007572827917078935691342357434658253010311425690157698429888827061838766519454697336606207981958518746696017048751572806383964349689183745673172564297027531584957715877499288240305382840171741292653791305453261840940797440,
  1114260933692823685804665083367842889409469375954970174425314769033138604432004399309883079124938068125438376807457698252271118025496135615303421711066172293310639083729042706652493668200096364773838622564986303903202969858667095592969706089742073720782781800938278111413581929968808799358301158671967139224018014897769998763243842087332902783374070445346534102785096644363004071283214401434090560937044348918514401968406703678841221763208132544396177416977743418060393518539958925141447556931341329953723225866407066340569247295719102857391965072433844085140340060394346951813642436684891695149300575895277605114776303711272398253260765594764789575609835146041233918913694814413742739060132714894504083011346338480981053932049074940379994834023312208832657886234436017650052993504646214139760643121870806513309405447489127056365307751321602837663473869929803421704713121786306435693724692033121348616988004297084534915833124624703760008719329281579425198334292626492880684092971283902861689197555144698341599170444708320175998165099312688615437734836702185980721076711714435137528382407304672616116537762384522816225734805186762491323436329218920769652736,
  2254343613846098883676934718179728975851144599454507228844767089926301461946315491635208600094087188248550236694512598238771786177444279030017231674526484896224587922077731463959022344968303649650670490682219418717057744650696855777824311078234455002478036198670698339028428975556473444274377364708781705683812426253141057927826860201980627548706008838123445541613217131666437504021583585100515862250478974619315064543565554325612861825561379227650525251285232536076112495532122364117410333191414149629290982493837695146225970993270229204288809780562606042060867588779690336920300933365548315833615301629549083891483935974839624645605698402045413017046728379340745964933859447633998900664932551314600478807258391505104880284821191618343542468128105332293349724163175150338628768335542922627376839184000817090109331595598845117100081883091435995797292185205514811124745915651669115540928901960526010490345497306458559621910192718378988623929906813089708921041174655778400120306618581459199203435319689548752524087455395908824400490553124314181531187326836842944827193235537575647614683038162996647680908023161302862576073066290326205132621670014938347736832,
  2324828357637707597198740254119781944214056360334473872315426970539684630402970230389150285466826618634432591377738583294088094602138611587537221871054513064678380733592576912121672629862879261591214390765040227886495140677209688380734213285155962785965477946401701846903880799497550802759992303868210323546252700397087248706190291460429879159899534770701436854246941738827972388128294341977929570252025069002467347057037408556015310692507801060424570753293505249532452443641953870985244644964306217758052245908544392176125542123271274456524357187516835472051630734431851431493360883957728807134862300394580801362590428491528225602606603715439840062503803295568583504737891610143222663979957653194199774133163117252052188456448419247407210518317725813878487396444550322545367739332701510813276899457243012767621511181259917039268514503789823921760302458019503529781807692013120587361096280865704709396035838610701345443446245347482859574935149915403765782500194236143145342414186259438167334747380852635352214463934878304125036781132755604736695294399651289248311572132025706484520857357811897329782829884738588885997145155354795999695471981891411899977728,
  1595405836270976722144691204648472539749481601740880866159567078756066081936952714856602874322913276268383112032862223074293269183042690536625112147609422642831953260638072025221532374502820344126338353014346279799868426227448722870618086542677572273749324843903046842901595383850466495883132289875461652073905515077873652759405245332745183845212749529810231559418572365447300398808950811315885353084960508674739062537428788026178427953611222614216463340347873072808786428921693515382315795005352667052748659089723401125265521456915269226960193604998739001188259237365891400891158699174076579188315517702006941787150202259273923044692392271400454872683710420237795919605071579747809195603680115790456250795731906928010016261647491951433328803987323470124492242458602464002025692692045589954518916229178153411368799121921288409161658090248056422626400391808345939159034503411102856144106636869239402059400946275161538843052759108093927935677778548337845328354060698421942134282881354732940194212213115562226234738390002603867516481437345731429956179750758883172485980110497355634720656271405929383469694165406762661402244218682431474985408542440808094108160,
  2246096548705169951110493253779442427189138258476221445387894820291643710734107785397844243792273373076597064377043144897587054954531052464076743071785610794125276002390449734353938372367326055874216439332043381917061965266893690072546094318372065453173027389193713886788764310035147350230262845594578313359124314337590723727758790635912889112446635036941022284894673398186028558779348224406868346087463932892897358965788393713375149641101857149891919806588967045830228445986387026694413283014109618590781926751977682114046932646847359683241152478090098667089117640739768471063615596166888223103293060220106092574501924293521556406638917865880607830527662735759164292278795798636181612310662839366740684087610983017458069159591937067168064136166539681212898191247458664753280766107646684820218013273729370364520082045609062136676930404230933924174599268995437093207015738152496806801449044227580460893170345601169703852908260712748519838575560872279906510946283043271612723456661443193910121629625218801922969175800046584309429481380372135837355408630826902784941189159572468376893932687101752904918596574990489002506838325889812913570135508780660985171968,
  1902590955939435427486707733887116634190642740864248553548560499229110644096298320795395523883450553639223343096415285451601052384758783228971519870086465305152304582791274729161807661455603176878784924348381364508902993191576291949664621338206801852090360823061175379688870208525132256579067503242123692343106101699387026988098374305071500366009855801064957629189044193174172170319050580871176479020336207573841950249793377206648340217477895647918852391982215919324920448608077031163209094955228947836916778704439832497082976873041738393337585627766169393818891503889034698253265150757212722968819054665063272834656267129252956609240667222640989115964675252452464225198336241628077666540890926023039035864745682814121873886106636574534836337981213822949085755907161197809437215156888932864232913101448633618948305536336858673287666135905822245701391676879361257971501626915231708851039477048142751303388847814722875284998199772241946098322695564447601931437741543945438478182249230230251583156472821866321945408554717784012507319428774729981541808727053065295901129500157539033460440120232992227308160726381754402125549073701839950248977998626503115934720,
  1321250306295437820583853984466356812874950798318848445895883348568311013712224341513314940992931525530676866031780439690183147573105529377030046891572324500213075936895167785785950522523033133999088620648316289087638727634720527622719978979184647235790711413040990597782096909633058422041449204966030268442237524488445337022377827631140648158100028006513314759319444865833445762659078272721550109175271009726823700776622873047523776397193347565274605407832410321201523547358963033299927596349457644471680772808207734938526561389431813304803671862537033222872033209166822530696283232269916916943422187064732053560406429411426273129257696511132074309153472909895653587225393933943435885794012998199092344926629932277768058533193795646936484088322964108681940711961611017997677546070235978224779744370900766269159339064978006794383957852365314734163588100510533963779668351167800594515632027267049084859287316821824929143848892081501419898619438644131549908752829069573041564008913116326608509979699430722523425143882869018722667079370608290842637870985245745581689676557568390668513290392613373611443645536852923469819031010326665224194368863049131111222272,
  2620443945832958027307510993415616752618151791510208765844272364373087037743066972880198307671277420348943047200033090407321433053272873323076026133250915817222619598438165927285194342008176699381191054224660307160330338299455836260059697975791077789112533691105040795348896480024762688952244684247521594780102930790909158512324354390139517448320372989822899625987224225810834563887912689073750370505923643545942184313070734503068677750497211722626602633200304031453438909252383501300763490421709595453889293525147402948797793302328834133955683621663950126500984210833845309786422166468534229135279998329838831313199423879372815821210927669241634982536620476767804665261800473943683145333816323926259409094192704528841929095654754989928081214826981421231704335027208687692754616047278571459871925018231167843920352598870871318939608070079968913191145070166731655661239948364046899565070110381469833036994799489854664594558959376682464231214058464979397119125746195189277753907826746748187616704177403494404195408863916120498007592172536903651047267400927676592674907625441966926413399762261226704005748887641068824471017326090309057976207248175565199380992,
  2688712950375212483679332107562230516623177713412512708424839892849377876541791401210080719339270557333259517232461771646410543633284704443560287085015951803421501957223140093453635665785848410935602682666674904899018732018683506825609723442837037917568907422509640145334045661109847777075105476162531138794881280984675162287620382566355089057817345080342234215608769381490911450670771280756629007919173792095740007248270903580564238976800179759398387767633752625123167017288304880826497341523964464685262209792346795747176818483606934979037223552847759810014854236219135318795982780088782004653419077186142917397925763836497286860945478919165783037727487670718601161960311977903477350703081117453282904628051329080659478008398017683347632433608621756106546950235100593919088856362365244110269322233309255561485078413363651434399709762460637386145535041849078705476287865755631769684724729480144561413340762352667094192726384077263658853907871757032121375591453858026194402372310484826750351967708125769948042934261775269572297188331649204826114546416743257608500540171645689436602384111448052833027088678960069146256064376653375967871908759087183998751232,
  1878375320718610006231575457328529140184650223155826248304807428103059961423266869025666144441735048733346254322405672572784383098695338477185845553749833497265777004103746861696932880088343664149683289851966550270415783319699551656193366986421948627504571829122183156448073196144725227935842253942904291203365132209228247866185247663349392878033687898569080482512771435134061653533347528978073611320905791969408118785103519043165554794407306566074312219384300646888194893964302420580841708186108076540249220678188102628728717261258853174533223611082804109141925608627375814074907406615447799361567654154717747295959090952660668172034211607297033200699297811603457756560316862566831543636615123201657153510608328567893338270621326876608027786640360881190185430259127451450215522922351387625003650002399934573691332843894524079364413802245484041078149095923108477990439119089338806529261803245895629070058512036258810937931046122981646727692943518016610984015465807629516420829977035144492826386122691825453721888861148508550617548450239138082200899787204058779518868416070953754750250925227800467240894833080566406761206315551938667615297270558951168543744,
  2309956586382654631354066762715198207378880564710602649645453497443475961074746318827469642417526083942050066446335011404366416490479837909963550245105573320677754504951811380000607368348717618586407719185828668463194656344495962772597070664312367960709986789951612380763348427440933979815820611149137388117157524875508869306924217293035304266520835793275635110861611496635782789591541361144250852828235280373435433759121566710601344719110559948349091432470105743218554077278967292990717452913434981757056440267678759481463277595557623035215077675413800925972104685996219740663861135335411147712476703316768384023312468483412781911442774898165581290212351560344961507990931707825625493655909289279605906373795822372434402124011391573370654802251606830803863368134598084064439498290702871928921055852691959310059127100975019554310366243684771144219611306501812321775666417978161015416123272474257259094828592356660513922690247180313018531881857797098705220088256326316614813188408478622906148526453410465707264086634352029828832380387727445155797954759415657119840332572116761636127668854558838093187084785693620422921118776256757981943089150703306335850496,
  2728351522070206965598480741965491447681084374095165520495633349856192452593744450691679249511643180383860199926654586173624371034517946788918663272847674109396163631500973347793300021111819106026601489177757273143205823963774512249874983360048921653072583976492924293205221605264522211193414778133871300515319108349363125572216391625481114423617172095498903909574457451360745844829410661896086390039871084499676882250025312006626475203439751722087285603303062989568327179855667580867699279954476918784452747160174882449856941831149049516254102240993713977082699681492552615741451852381949770492021681043405343133514362678749572612111878969567841561983776812457378640755016323243061538685833074926512636087465403144492655324953723986708345202563052164956315444633655377418215844795558242326454499796633208428987197444554335867402133112584281876728008434874830955439036423940373093433880071114644984484248374688563527751417802778446888239830939710132537672360314669888502420781227551357587180197012640438369021146325853026107302112728724757279802912880424293390682045775870262512196384426614533131834728648721843212070549088046708822783379994201998494405632,
  2018207505809605039236995815763669180317333915607393671514196720421144862228595390277250350860113796711527572952326702933709125620144533637848560296191026756803706017273390386923076663856267116881469408435145792962721766423895636677863385038118245631561482230220344910804246515836445109551977923753216795981922654339971772112069338330106432600889486301129106381828737593249289692800844594149488929283712480776447069250256014354531226981844536867028534937226627314463318757974932226694487530661692193097012235440583154859369894276923228040862562645896893503282855627937954453375195245427019268817766446986914953798816515515438131221071106761369077663459177929069531662251728666593116553545523461759901683118853431868609115765609239254041033238504082198346924083882421232563360815813670429918663102421214214793126939937356379181702709747249418742655469204871647218337913855417439063433276709383377960854382109795533860196819601930385775198217407225662007752115523392558969137221375866649894897951767086674705651145392368242252850671326380408451998253737762178421662698180400167138296119759955597559152284013206323736681132015076726216393277391396123743095808,
  2655680741387931922163007989185127898874394039852138994159992048061353805567335338746554369365723674322275532784102132915262801020672613102327354162381613018978771425302400069747510414890296213265500151979383898827219871124216724261906653275963567820608005313905120480183877254154075235304988089243943578130711503480467265670592712403508865016528439744628986929712840946886776507894637140722306654726283859116364941262988620412454557081009420737784589120138744319535041193682310036094139038113858629955211110668349505598559478293072878730006917610629915457876985148875069211745183872338000580345537335992056193445873484156095010637219271397936880385399512329256818961846767427521285110382718750569052499781163058047624412274332525951432479304518287400263673929326992784659245816752197962787125708413329878256821753318771755528175559318566728721524814622708317204861156621444248008318638180184026143204316455361433357311474426620246455323796407945649251648460473615505022594462977385850893316185234849706101060143310607719249957046336407344323318024633455721643642197351523662679830754861758317196662932792497890627520607409998347599446220937441469334557952,
  3170418491557761762266473449654464140240548234151137980056389819366415804012985296658221458004150139885263447538285579390066033952300294254335248965573846186754749990092100475113980207277409136168735333644909702722660242708398154096631164512756733858950727959892696184010966559303874195269640178903671762372614790919172018172933262686676073925786587687968084114387995631868476176164958260160069052366066868447724428061805709584502876069493147914954176067135362994238458667378813571234648178121287643175732158576107203191308264997777269418813278092218791088480313488555029944014235387726940879896105089239867662617698483142057200033995194994209401394217160851171014446838317799794828606440718950477163766215215464905473202132938272911540782766570057596382244875473941022107205405955266666764403945023347218096932369075017948239076547702893593476605897645026747819203509862265010170875829204060001276360976141898641313538490144529678435728388202958568713803571496071706204720871158373825124497701619347862116600704667373857821358315095776698793445853286505943592760900737479885199037280258874124355567582845681889249000835995141496830145998111007100439630848,
  1717625001688754547821261813864552645772145496376445193445762339687325595067478378388653668748873118491570061795828550744119853460959375529841563317024072239532496972386245518276829191909144582664464090937088410078057504568807280921129643479171818986851434688426925112515189603655706383061984589880152630079893907484256751632985593283616346498739023445604599858490820047078705073169789258291627669405989264427249669772981240418031782281083459580472252890389951141640098649813131831951424871043365324105377132961270373525328030818997485084235163224060649793584037640987252911244277023755856859425063013530666929889563234554331052307557109163053846430203953948489313784558059828459027791464847353094143331735019926962523243317569569305199675465125007444190074044327087752148587535949446884403222512498160216250935095651581101357307558488672136665895224573668180516014848673999960076381313745859775837481659505714504452157300462773129283845603351869766081239363699386775212194341814821083617061109659167542398474700273421973539643163568708722145589029488039838693295443703274624478304981407213598443633951540338415197752919603181112690603060088340140494162944,
  3234810221704590609454365275223547518036505571467840905412257448459909092501602360003746593469780167070033241359218944914458508246132869869502046055820007421872563227312459392416076876508200355148639294672460119117703416616103641267998489339303680025309673069429383195074457971962988550903017901430934499048861708129883380904087933461545295169224390798900702202801574076521783054596734568016051567501833776941831003927321755710614843479413635076356707196865623767058135742025225693431319546777756020497220331336567713196049200100214802986238138272690309913840382044123396373232686940254566372925556952680591040337975779786890532144822002389853496550947469161164336283138616270899306100959948288591344327017241359760190788570028468874110833170816637357465386701402906846778743759248534592142616415641421257598431680186379843046549113443784576809064447683001085619038077231222108305708190898149800421872973216671097125949498945244242813051552658659424383279592232372014343276212364552485871020638320592804923126554889770218308035986754359747200266691268113892139951389187150658875306412966561761270209037077791329807991815710653185087825626977623151877297664,
  3071884649228237766628286645854396688452930993896963369757440096070843411258639634724045148661207035006436021109046808126495823381876862736262674117601208741232397797739450559821611097954481180674157862954039243748152763347818113698749325225038150384901611081245546790946229654969774723518742408088110175232524580569721166476817402877045082420178980832539524710805132698754166253151297924896594763462912416094241393966832882371749053087003206034392102246945193221149538789024666377069022356378308989279970427257247620014657962452325898954387477160749062435445866597364618222893439509163387019770787945171554610892006805790768168073494496290632907568876720463388361696065862231662503606618688591500125501996268464769712190714805318615968334658576716190509974650737551795637033629497698354744327933936833381466331979105281136463610012354356660813714739129802263286661216164167196842023426466685573491615239329519393286752981554494011862299458905801783609202890836838935713249492441115379760425654183686639421149643882974808473940357695025885516480259092597519768790042191882927954479387744525245586641758902673627008676185921909786801366812120321505235834624,
  2219699782144656262446623833244325799740683090269576833523473953560036087895453537653423052716502215417025563100459604376764609298722819838602013646562675986421707800552754554366910535257540691328444787414748616944349989028506491980195235130969096167811693872413631183448758238412568885212633352188911169292187847727114086042971440787875626782846561682423506817819989865004898043394130203636880336049671691937796817162077478039989701733915253824236880953455928263280512536990639047662145345340418291189437167039709103428026060181389316991331943602905006135074554652828455986541509809316914378397986834756516880633795519875677400327524111584891021960960003384425691998317896111230769086473748655969874830063752173868984287071018160277818148274381814027569011682847556147865674188054125624715447553712436924676994238984053585718811178896236459956830834355396346743419609613791234468587408505881484149684138506848574754721262066633169086539632008939691416002295905428649346015887237626547784059574072404089898224198007170614217794880522855071580763046065753977235657705805319995246272100228457623128296515069771815214657546108717765626147658559386877696151552,
  3522734258261746954903940426108102145885317656309494064188920596731379405831391274390386195094900759940278227867154767864713038443250812676511552249778995160169773171797484536204373210528677359201907184237219353998262594755329314084196900728138349976350401222981988222976301062533614776306034496705910634550084355689943173141174710107294097646767701427167263418810145361982018791723210550665827677263755163283123167335332070656081251421195613465086863535937120417904524274141609495082738376024165182037170201315536934015052420537237703703335083636284788336366708568040673610026686864696027262232501204968164792471807132259367673659468173378574294822411556643299047766105370545751306259395630196282600034724642980357090482652846933713493308326781746669129353327156103802551596340293082491598341021208560433869752194756906879671727527423283215790662219135354644062946828266228397751491084000528757092884652396580089857790765590181691927402409019784853817382420748500495196103257261912383074637022214104625746031893263409425159098332536545941587909440391856466695739475974505241037639653812218520308869692404500528789269863998537063026764862991724726261388544,
  2457519870300909913167724405061045878215410983189184343037167925553890913644129365585843376230334824729159011403010453980554611403688676224499942227142301751041658201280887152386150892515906932279714035981819564060456856271245654076680029603669295635313703826587586789364902001492425118112628685595071237095978389198750447716495210388457351822919157009716770409276980057202210360019131216737510566775089375299519820750886442239162089754433768213341756777385589929919251271839336167378460241707508038192926550538176866320815700624141614790709234853846539177455335433029406687026287187686669207053252793183124714078678067100677280216744813270573115553411436880175612623248575161480690601679245811794653902844879215717045003222571201251972206958688173689616759409087125876662732367343518763161561703120284050249794751200386389355426501784798804864964313687594718904826462103304347772174806937867587500609860236412515270758820433288608219171666431482209491243392285351722695938189637002403567721630197071201326551712519237819109105128947171639699689124748184452626161249691310031531694252997772477386912379348332836172095664294374540299231300786378679475246080,
  2219687770225552476354004247871994971038920585466121754024228708214906080422870403079119682871842991390737959876557078948614865195395203277745725986408908017946806842194769791707533961274322294589502333609682690286115928689501847159087133214829126625274374808231155212557182709330643992048976271245388112951150426871018584789938907262564269291317851575484216588397995868934664569735671801846197748580023291800501131640277381493853198956625811420037613548004826721403839443124266094504707068753357356462387224456986437865115289161843919360612847721357843905974144569740086195999216511923213302268689466435559629749138814461954939265901876851900738553913130447683575635500467357064075941013254572215936180328248460277956008143786306530459451606173703834664777573649135238716592619509505140706223129941407082690624822450937218102299593299280978759384185933377875647588109711271978970374891839521563209473124777902789855394407760342158534303685928733903832437914204636719386311590347150358675848712618805335423545556452124635516978579730116775386188341053786218395799232365058377129574951707127156585398421756929224049813015503010768198005693112168257482788864,
  3734122870263968695523200723403793322409601691900710789840959036279105449341752688483136385201022381436836986472560287708938911657148843522635083535213527067401562094083376709826152078769380059269014413516405478508062780327316432942175131466898110697759244601630767580615559103552603494024269685289947398354786853885655071677317675237956515449493910036297071478511316988899377449161114479415112889451122056379807780965525053867512596696292779402942440559710225370639207679167788999724895102114053829226444415615124544369986804494792538796135156445824188672625463629464466825330174751174916149461057101102227184701154857879351331629585070106959981480477311909154571141706320839187322071734253654896402360545938471200143867702847305090371906139022637349954218242669165046207117653756141850794858428184871326703055896439824553245327002573442207118038080734615737096714079215234184161524656618154499287400346795475997013551065781607573490791228469670180020920175528699816788566633715650405354583144792289764466679551133694115309351375632882514612387636200559220686392506354768558232537261270618468249909597237360216220798471139805668966645297458110045865646080,
  3633408971572370989091456843265284997858623933242146957783775015981623745707571380061525654452362814646685462371155230692232561981483619545797637043644579858906368722785969291826471750635174732705524048877996387748256805610919912360428702203477112830897090295357351520294764381504058603210022617004783664460026440445929203433903872467365889485450734972706387609202760823858326384360933148550420606619428914359666992627939199273123301981222428591297361528967443671497150987427802862881910447041247257270757564941807473000994816255529646268487970444670075088864781696973972530936121371766525117513916201595774910645493706205327183858860138733942369677331874292449595062377031935919137263627017587776097847693270778514526836626115238801742460396497661623316881625234942447544874732190186233830329771847103942790913568245966249306513690378802122830739592791269276018112789629285356786683127691463452786587777158151207276052653819068026802594317076721700649785262606855773375303927361594352968624350821591803897536018928833465346113600341868116373523336551735437864071063738456564938574714808128511496133811721813931896571065776094081820874802010097154582518272,
  2259342788827153789918111495550523281213398161534266525704683971535596392406471976076566854483792565446509128323739645241734916512312039354307256162503011878488005627639656013933882056554981767602821277707727784973632451103344162580726937300669353375113190144566964215103303040927018169990509481555296185038815592105874594397020019982483702814112641315457479278290534570689318345324236056096219098079145585309578809413548717386976036284095846431568938543046122058459521652116765225954999711218454428204533021606125341020316531827208254668813600642601149314641034197395053830994305776213772081204605313761691655424905192782131812387470477424924142284083742670671136042213184703760847424349979314818687168883777399227068900836496203019608148857138649358336008912741526460385641148205119784344296560442843567665050068449021688388473904902427351640408343980051436734710257597583184865490135350140940109855254258649178798602689106595351862621645426090854013869896042601833869371564282211258501064133608975905365651262233569654868098635192488273191075553981301836782330393372803870602516446448842067037912243384231520808880819891457606105454652092463685734765056,
  3038842713773506024080317050309776229207077096206650011250565752828811637317391672394681789755851034292222111778150908579420301908379949804463041043033915903936537435302485986830340356793297554415146437744476672407145018907853822941325970367861802083856600216480705028732182182031803931258050510275205853838125410378681811295778587784599219631062958158277314482828136478517623867395081908735676833306508954704574725360405071729415998478727189774722879667910419190272977655224842533346081405117575369536844765874743523916521178820923455850976466493478543771048899614649431977350037005691399310415736141900783718220262930777988999667709045320233944500048744572314303245641325407361221999612782129223995378213676798002426412651446173184089399125803673783874040295354605583137259728465776673972563474039538323343373094120788800156981898740939226587334771704689730612832283302516777872135676713897394575172578583487790520774949761991129524792158105840777155274386658323560830704568555935148230784785122773996335837883110494937906691261028788623414024081586333703252141039727592565308563241450459316129309091355218063567006952023913266003287880240431628933927936,
  4016002779097232087193128263337878485697765461251730720091138528046525254212845252868737975855217917735061054230027119691475808854671256274531658477858806102123775497090046077493323487264539438712465625747705019472923096783022455700734874961530183897519484040634514286742867823382660939120660217307257087247538938663753323675332884558173941910603691197075807526071785954004561492439705635325386151415855202061394580645109977334630553776426085712657183975676696733359043555790395666848918386026168381355918262258747948631509440796199646545694759792031473619399399263656762987396943300806582184480467368834973781358952543361227347674273942891149569970334384865388744024452833180390719034667062691427174232355591824472004159305042078170129519918442014487843942025586174542258221895880351434325877610438108945163487966640703481621839033652334526399156975801897002911415251945979645772087890882638321940763763542010099490821424700069336581948754674315462793301750525876951198153796933269112407807451913522709802082320837428602281571758186550391029447664472937230319911686888872753879887665839712830580478073040964481139252869187572025914743423974186345553336320,
  2312189866287224556507074325715128416111660047778029974745044792410190747314324555036914837462918527313905509872701598833625166632057118395043336281131265352239432624394673979563409400769763142140576458193971647204096360523459832718052916071389290777312267627758050015428850864134139705342789340544761514559607926683948906267162326979289200635811756884147708243592422780728220167579055143405733703386138375113727397321476313749510017410823078922927577859829212513868422396707761189209680100139769090173137794641733920427527309124382031909799088818169287133181865199031402456128756566120741137254608362799405217132218444455640101722157594207638321503995036359853046913090614996136661721722324391517066116063702165623319344445596229605842355629358586600098464273601497935141898055403749387615094488790088551019923344016026060770972037519873299276528903882467645812568552503083461439101407851508983664136321512689980422290378862859721599763494559721051235894827596992969935466481441515939659707613281345562528679350910357076783660511793414467475224945112367971393906312529523156358608820603374176029250842151357382260929464124824266255734610512472905787380224,
  3776525170404105619062813845818137743602088799811480405447110093415607700768333681021326409237345500033312695679675282344543878170670901137570295742892398302248131072512767200554686517699358186631176480896582050901194931277749955862593460128520648011437721947233408389847242996592478545533563695823795533979396193121362133740387254032643534854839307933402868556507111504732100223606169225124190757570571043885674601709422408117285562223863237112412476720910717460915231214804809300105801470532860175688947690775096853305512590795796205623329261683362853186672669089642130918649008753149733505501077141412314935033728089901483210656334598786224676516443395158092482698024789155795711401137241938786931596057372619041926925163401252432674257212766611158470076039015593462549733990924291803714577180448682296746437757371086275392064898680264010335223299451303946313419871960587306895058250174270137878302696009265237531331729936307217945811465037288080109517791651183531297606374583504973821970628431341594362619501427228297388133445490234632168801547984673267443117991402842154196783662089727309229689194818909517807641105979738628476911740671156423300881408,
  4227403991787141116739316090729647977546944758558658443396800945508756229072321629172045144896597333045612118426668611828895595689406258045426077818400710781940987493479585218311861749282941414511172707106257873703553033078225725351462922075618174176763686964307148658063422258403374009043848448103513043974755079191094413941475592845950756373005309839611405133881739848873073180721985202683886448414929108877271586134435945066740425324624588276764776928518601972670435337976749560233706255582114374741265131897154840000209727019886630794018202341610499673711750772761065802554325167211508407099769496636807434656232777849716052702359581784479265446468735115963508791447517162090075817349929644303196234058669104149930561965238816204347180108732672909800820928150234471096769070646104280935849670498591871241003598737495515407190722984652665555864283453202241650901417363735226524194686373480091438203747891056034470409207185028178628679856194632277185918849364063936761953508993466003289873174837454652065239276818524000096618265577581025657137407614493368833428194335830491722552182630752255229026721666928078099538464926485141029871956472276769568726272,
  2285771544631521924112574997825608511433669227008717179148560430150722283060315050635622640026880272042598818245439012123475788524545362759535194040503247981817315644549252455524550812010425148373256010896983123099951001339082291728485845339870345424820255774026955763595335907607104018017924404868333464552072160688564289923571589172283769894950712146236027035092803735335953525494589281676289616875951908960836045984422658158701155072365552421274386883311782014404564847521760010765681326653251332167683167220375303793759162444643760365556955537220273214098435634789989323737959180873474537449701514877509259449224909488821655947682374980932135468054094860463058659512779911419530332969393948396937444168647347028648446919137653707466518174830596819141512181080252439117885523413898034481736699746071208748509236915527944382845341075995577286755190192783500822571036629540286601525345441591418704070947186749389706224181139186363800219570477465535387225364719046184966952718186400792386645167032360287402259928490154414096072998634694806600449536840091762272828916479474709861288702991952071502526227557258771704357137783311402816903929417533262038831104,
  4278579974820113828118241502205312237378357142361116462250043754135480344481285359180121933667256738766393072103784429381382956356684501860658604887893123856167315554630616832116343990935864815655246368790306169145447463478497649412204764266096732784486044285242011399623296857225212769556924666475986119575897162466362141814651372393543952148059569322490641239203589744799446465810290266959308196322574734781983350593922294274400452734162814977494158443730516595104359777797345603507065262387707021267192445936168448598745488406050467883093971779883819259833461115692024795769799407917428231851625578061519911496378672308302999796149878644358178247687077732204897503368126650369909323643578756124484206125683908566531589554115289237098870951873449027218296349141278279832159754583864524861591900300741038191677231819905136279754347302401527413766163782690158684728067293407756491869079788537560172549711434619928146656101990827362248373001688193179557578323691830956763763612752076577142959271685763267755848511119667290311091512359171746373288500457529602555900995401480711360616560184113256848699301629940183740026091711065897878677752787803857917844992,
  4438805203874115013554804216431619490251520034133002708856720169820404860922346673470479361200006496057667922620409697389114989397664825247798441242466324055672110490347393448360529435672034618428356979551058786544711045198349557730551988589812657090964419133212002618095133071164591670146445766852638851396166913599251091198741901219715248124142077396311499647790583559542023562712617570571077706317791466138105098161158103769878908697623303444673594264627580423323034144998177411276217815370029233985248441912549747895097166534277434816322281638377429739821823826585592440132696060153944790814162163840819678494099000161239490811956038035710815454763787486370451096866304931282819392174160409874316335523685163935550483126974973276356476062075461640764020025918588169968865135179951521175669646192794443555454518632483962885734800162347475525662575302419640797747690441037544245343828305984642882307624199186864894450773905007776936980492768932493022895741597252957679048206712154999282958882140469952127630244793304380133255701352406950542119163509065496620810611016018286388510031549050119263420715245136492913909341468372979354026416958110818633784832,
  2913355633291477378028220309929073212846541250474683524779629378026573893072794608347464861498219315012615326094304496758636114735546596450962000310828406112411736886680241408236683646142925726865776150062357702343842418593947610081728130576417502155841466709940192140159075988713959272712571281705738927794314169060936868429244724631983083655008069068195128648850718887360177469620186354102568925591118279898801335185186676209631160476167187576264113689224896024225863218949184013467286166752916224709565148005986442726852683963487024638168061074329620679246668176201256074973467907247666761201772783068233537137287904797166028518163654201593218952093808177122022390602851212640410093599945460672809373917019884303438615778499696575888541592748556722999976658843750870164896411023119868206336767348668301582586591454520782448686205788427499050839094520707983845876392862766242718831294516948120812164464658274073344497311471994117969077388470564403893150912991486139200641515616248505811562681355399459882336743082583959934235883019626401554134652589999876096762849488850346779249950601619309945603830103825203247023703536154272325001068032998677812417024,
  3924063825812626923518945171575595640337545656893742234998369763989487338051211369068353132630272259526796007134504674164211320903486251585116944667291345409648101148808534993210146214297323040482432705247614254269200044825740089974433787120822236392357623260519057085533263285556396099520101429711486720437520894973552669807893315940810581027891496080083795269455629551767287806147915093994924120665704924643556286284867453635722006548625463491007231689261892389680915021844713077232154969812786031013427456411268396174921626938120944598808271090398309704638614116026408334311372601638302858901888416712829222777542096792101507246495485903040129999833843565152686936429333592452138611165747004400790549131665090269156859137222742997300162731401745283047674936613499122881922949293912718069071850173895799865454151311403996040261300134423874556583489215693574990974018031176819178021396884187825096404818054278491906050692563032821819100338802314899607144692681350926564306630044689528912785206342352929779878173170108847606661112675438443335736067073616324241730624875869567371542096096650282679771719164919810163378705411269336819013024439889327565053952,
  3567360948862195106126282570474712531415779578603934669473458418632485480992342447709677352272200188297842310091493272004583994301903606729812759104776459779435593753577832109532428414914258219387546814999674621286189031339302907215312972329464605913482433393596296020954355199052701688871524071694465781492025938055204454895812915786490988326224401421877332210906055011117110879896473250182090909572019204492264892689648281995887454785579791031959126761969044655447033744842522025115717956845832327808968827088367525323152910086325982427369508504154315281879943500416007069020398100271012420802668789186693473692054984950302841225025082255104491940844858426291114410535053971900105307379900445640038067511483811670733842736011452176243094775852322656656894654155427148546478039232156536486535591710098672954991874413203868505894790272813726939475467084920751360279632929875387020613581845297667120686520216620326281936277144626567274977504122548530432448160694119116792308882686528028756438901252502161877955402353778118273038304144225961406629815032587786517168962077266410953589130238780971257759643760787509644114386701181957042080872610474519857600512,
  3146751500431453030817642856880266113906890137551127346983462505962964088253445632971397200928063774765215004426633748062699479304465715607167925439601673070583248758012706633582506818836769190860348680859587811460288309613315605329496234783973848244674925458881883780990017989336901511538766825377466412014851399030277241881378499075234965730631419782734055276899955845469214448123717325728949854287730767632237151685746844523038622157230906706631946792234916061829665535245554104887132844182755912595041347526744151226853667651510799689534444575720152970881402736401520169527454887273864379178008434494493053989825083902777602412469174213617773910050225431357757959231394986829458025461506292833967640338586865613887589574086594546234741758362603028381384933621248396499595640473684052489809981697321076225378036249661503452300136949391552984108555139759707681897057949393821348210071291269234103421796454047437621569678251558244934886266500235889707433430539503571469600606521305312158103740370917613333496688476625423941260002295377356902666348412965369226781709056307057338432360044917177072005363916525177399169121358848491448704077305665022112306176,
  4379888077907099618990294841092866043704735094307259700156491725367972819821212058421038054111471350792049916140725426658705496641158916373540775019952642176202237419460873078937469389242673920438902064968423403652541137702025605706039412473934191168676599971601048411189887114736212333264070007865598044465768356485298176068239284991535705297292016091602749251670080972233615617490532505211218855764380351629355151029809159095932871088430257814506197271371169218975643836509444885242929091103050973972350144150168629391323755629032868196841249351916295010698712062743163748610118581796322716696126004750977887721637909678907532887174413475349625039946049249739443763879259399250376653061746464832309090331953723995550770373546920826406552569815014938387988087142636856069100611314647685266121827785128616410485054113869655515364281766391993641000572744422469132199133966462052086855049116733312582848687993944771046310370637366761811448919456268494478001464572502818479143757083052398696968105315451031505628896641533188158712662686491694063473681076567466410048763952991643705148175427782404766978665327472429577795191326128872313923851280511430496887040,
  4571490247867803357985606915969250813060519659983568406757670001313566705296349975928116083688853613526008438789258299828967534673321314599111692794965744706525255643847815436833470173876597486477718078840811178238439017186302518324651849527021419645921075611820574360770351688603552800132953462544875766458008014743063570975316393327489117843317865876461094900318811497806920517985982344065367997864898979937649877520833566236660652598396189680488002167535122575843092789324252812347047724384704285179409714767309035176284631190445776817927279590947165860715947731100880884794783705304468741833654903491595789798137741930042717385726590751740664458068900625705272855955913600047579759019460329160360467064239958605482396757516876435253318755051921293525075907130444922595386964712297449951261181299318431470622055067947262362725600706102686187277811446688011734466444303905101282426527686408118199419171437798769917499695619257443715577162108252810279405087798586039210061883986925093122793966910636811112496092070764823702122325665967941409597429457097130342668264145070209432016267869114745547374851630197182412759307343188872496480855685828948036952064,
  2972810214465493983845206027899173784878655957909186112572996835219214196362397127499062614162650915971135061905176129107118002781997226465846124529530981274750460040108091126073838168213352099978675463305005093424976601718830971147777522149102465850021658839233608577686882707200501345874609237643372442882336241356092401396543149836652065366496270797179702002833136185862192129201183484261393336030484613436277581734008005170733332757523918279337073867208357762909425643838206657983935155113916674443430738224527151042353547800620348753175297496236667848005315195184887925597286103913926803604335468359427271201599278218214762389422688546274366296682870159339457007562381968618815370126870331914626088812591508097627258255039328420431697391203131440240896113543853714203983362225256308077100586098712981596013054889356989056740766671446157721273847915178250934988558837495630952977645277227943857105555767760120180508357136924119221507136892805170085887643805862892174280118721080702579668655601522514069012134574175090071395305185738912568785270236732553290402486432131564280334653070235677836667926014251875850193650732095347563038710813301387436758528,
  3996732793308869943190573476738860706605641568188230777908181140275003188566727747395682380091435575948373277570562429533877598210043801636682465653641325754613415019941332503919915586650176965653842521428255116521437811190422229237308035876616424346393714281599899327524429092792140072809371157133668026079711964921504407330450606016162079956197799809599671411063639131506240948537802785599531266942187485233184155167348772603142269721098055040470288780949346423628055995765028469787489433392780788740644605483448453611343106571104310304266829498716472547884939832841408340836063665805197906584453688637675309652956853034626638004867896573978006644089900221060012817301735831872262812561717038450363386596128157187438314104878119154137021735402621801179822147224223022269299069084141545807079041483730060974156607866207859195104262486875675049002276857320462586484305623563066233789965733315273308795268878344996167096035363055093396319974431832645261875847089920329677105262094326449746208127287253603053480121766167042420426512506212727449513862036023856930486693932630861937752937502640985343304821142492074394962030913334471940994761193962070054279168,
  4346866989085010800414174745391361681959498701357836974283306577443569460699460003991593985217755925783894671620640844019600337634573954537361948704933081614895795029755092461772029705995027893863038676136376144610647349267894933308802116300004333278972812430709968050700691536521329538629055209378264346168740937718652522909921860404564749927031639620842218382942931764947646213913813160974632908007233434663148405481521394966415379170970434090883827682840271591886966995106794313919058629494351554267670809387191183200190373439175858158840793705574922796104510991394371202826108576231131139335293643872209775618523634910031637932016855236112989549440109806809730832379209732791338963395408199445224868208042574461138040714559111606968855946035689366540346534252877769592923433889893667686380869414640100702469039322331632252542966551245591451450546177624978385471696549460520088680017395624297409490069275192224699268475767856669484420465685414951912281469428425195199476992721350342139088886816046111608453924621751758599469004054062003288362484762060490380890387057737760816908398937486662622066918413214027270003943911333385240433799652509762551030528,
  3428640531739483852257697826834652677015059060792007567560659597394830563658937575962480284248543156139902331797218027928900682837736129505106932836861729780200928248060778308422728407806833098991773579910653580356968534424244089521062258219370670303243366878413246225235642169076766502505576712178339710503929334412498619984826793808364098360845487672961133381767407133094056842019700679205164601945450241770383423608898923515833215497275038727468122112575163684784528555786284201926418938579635932663643495414107534120239415007100877489620036335884256253478669151582805436751853569092639914043359380187545399332405633742766512558939467579498762110016441731182469441094463758653626881601570982057231651725435707777810703894766316150801013752940800976657549199024036120418072961436431495908563600686078884866808811139361367167343354095316273625930131866786793460308279147356140331658824617382445987771968799748506293245411092292171637355897663092685168795954038272723672369974574770848062103625769752020291490366906182090146169146117259849978169501584293725709556569528261390431600595980974396024387231008124417941992982582859774794077405024228034310313984,
  45385347546954859440763908390004876561071370577969038938020248305762356180061334805119747476265485971050243242729889723865504196035614110406313886318310868844429577577771387469686838035963075264012738210503795200531562854397957848123729173912882178227576239239105785443515844855997440]

private def factorChunks : Array ℕ := #[
  379722355385070755070112887811911659284336057778296345058776847151833039930389956699941452741079741764018710721593204754563837199408687804912391771700094118377047682839420065509064101097431086178487287291014647266658285051555844272953937723692419529889599166507152431084183085800905468632332419693965306590826286878204991864533527028840239345525064655059736262841382620933037827542352939753857957205521566146148010750022486899021130323214000581165499775829942061466451982912268746856960209043553404443071525609049757608497166003577920481611252974153882041634625412727184685451313241170325369320264619679835674902528,
  884654386657144647446855724149865159155088245928083243054083441301436422941694165108051158968523456792962313074852538735094765785258501597986668823653686415157919771094077523191712307917382950153961682939844218180133531369683685612278734254116344627870360606356092805001815529390014986189700450635813165880175014439751711851146959665114746015554078649350490497054539067085204014188338510195889378982785943057791388276659824639824260180440098636823804074675506144631313139726695734324694015760947876433669078800159587070677337203787142789929433927900958903427337147780764283199942344652122792460617611350300246016002,
  1642089995302063975735427575153308706195457524627254852016145293135597587969003354573080469892376411863290416662228154854470358977795603759967404850214758403619600499525795684306691706056066097569202109591379115856871390410193135137260326481607507958759481527665887440473509557852930782003953700506440835915975593143566990343000262667413461894817047862603660361021057377337097603829155310958955565815515696992475651517852551170193664231445907643427530337165654680851871422749554422739483985508765665669093284086921582993340201574746751740919887241278695181019918072259618283390054886341745999902826383863251124486914,
  379701166704732824033233993279885208984282640205228585849682517431996119258108699919824660299217787904282167481254785454795185409761963888914905005004294872068110174185719653793902852473741829472473052876416262775181192484556822399282084172791053371064209837918557961848199653228272675343614580289234653378609729168436371085688978599671951595114733356823223991830693008234083273412960459984586722916543369930202159993739735021890152713678869791326938224687366286387595843145373420956015163739460567074352405989202197379393984163748383432802803893721192453327575687066290078851818017200404733737332892896414469849090,
  986251894740570619818254752015991918591697991979409773856030647672635588556850467605434245263395151198675571667981845472400460348263936317213470589738498671663035941753018150016724447700137799241903264237208703782530688790194740486100794177817449220174980059474112490234260611250462353350671088919200311610216420964899830806377441132970503023489710296982935188956300867812483231273974631498105917454037153274087454993039245581955909061030609956497854925309407683730659012289675263403284352283509899742373926497832320977791145162454977575627627213563057669834111213997705235995931803952769813490998663989707277570,
  632183555367854910369023046553683201057403114475780885438045377185270660358693732336953447634057137983904060728243019863315950712656991276621378512137987235162841662163333649536295159486160844487472152830389355969083419308994750630376240665682182104444274246964552531649646537599104821803560059061907613621847729664611496330191896631692290823328935445653226338336845260367074825011521506090153375726966535111684815873176035599726261363562388742762174060364272187058844501101476778696039171990360128658726094536235449999902130302101370203682015612208886383302385552635380868176803804661677774087806459601550248641282,
  379701166704732823999018389640532691886477549088448713628116830920876888708121443043325440983161472977277232391793683831392587278373253598948542941567158283070995950701007966989775897957388909972306020869845499129368454946223301205606896641503781456654164075592130891390849296151484424487837696029206191006825927880143223083393628177091431843732260442587041961177508026118966708811309742903494510532442414799032448351112692074286619431442181331831765882870511740369499782254222741595374411286129053596850395657633304112753201570101908774752813685925902754476566243098910946959932916069743509249437920779372773645570,
  2904476897332421614823654264983546497832796160059004971656664979169873666316782026939560224382153107599416440900427584045477592343894963131756189127969367883379932629442081306492846446733124258813653236672172528120556671328235103614333050554436685992082670298013421583303287841730878213580741341673828005607570253823685944457482168110721406547545807029968718579804345293900447051861130661963538241658466900938380664060788690819318719758733690738845341106078790538214210296279258935274990118161020048698556886532455967442344456974979235328002044693284129085936692288634377777003055884706882781392942156585484708612866,
  884660165623280825321006316082289260918314495567779451925108505334536541293443111956591216108576517622331949324437250610790546135949580266679997848770266405906094289990323952082434626318775145706982303833053796790739071997845133686688247353238161300448726606579049416877538680867057115492403327189661562443529549213587712145666160385446766757520853728278963231579124488400761308765374614883710148055881446333934684252877429552620729006198915420007072460485531265906689493494622868689387117771324000261962395938938845065132222399123746931980251067974858036774990610157969747983727622957926221090390953758581091074818,
  379701166851693552994121611257915879954705046876556067877828495113048564194542624053464338785107171171337383384372131292110217151760294905392903269975261372965041049950832546056927655865546510947417622484466740674853106874635446225733874557044651535750125049867697127408755349112300213065466965816679247640885913042813525971920744121301834497678778824760910756349106561730916572326360340355810809733632725985664538234832229304435159715395711991292913545995733055422853585805701925878706160719202952546391860043048971011835311898695733253388506075692839713270117319399252654877875364692964138393455963942811825472770,
  632233637791394384815897779148274870701795053588678639905903507063563004613468939778518106721644227508235702752982448801070412094981527254252661938830141962463485900222579692338814609089731596151677001448884435361742336293498723530659859613808309963864745944863222138340561497823966787014936878958953497789777444470093403924398919218442736946132410471617684597913574956023651489317437887199209671008495624135423992814623593322593848607701687798989022261891200729578757011158854330642427503142900249896532983682807391054623189077566962380008571483310266692203312433892630768453237229333631550020819213241677984697602,
  4671809314281728132027065061505147337923183614453317102568684654442889489748236071544851059278940867975153853019958543336334372656743557409390579660279985948526615348364826571995690599486975044884678271676313616170023004051753940732799165624768293020207713824535242339879528123020299943869848779305565365659272941141152381303506351524631951268702396290749451394265033491723602964461226700388476246952633147271622165576112547861807319939656672901403951761654081071610620084060313116094805744138284201905188242701468874261041732845065440924156949288464031282241916190687767519343959119274020305226705667087886744421122,
  379710797923068247172716284972798487244892213811007972491281259343368133239167480939886734253505878483375804264456049717143598170875502348792916876838167139788722680387928218472255265362538677809421654950669896648636633210517684199447847204468785129427269945490630759764632194370661350592716202438180552108482429020517792271376027300982839575938702788275905498479573246012175200802222654327285266697142516170337354984748799603693290563038970189635565548747933034799827344872551104868313029502581554364893392060072233785915425634134389853629279812454014075300538011041013141633057884278799588976296563410684518467330,
  986251894735188579255958829166192728045230852550996506562909416099289784541169960244126044529196300301965227520854697397238086153781294994933091230505281719286366038721830332810764708840330370392746024548100498816143725213658047063945160005470440561716106241134164665824415759930960761377817885447007630924823060418779635641429457607002394714827067668901327087778640309145739679442363703692626604318816377894595143675812814603784725450513491252251876332208099002614267791892238942975071221189792709629063100920842940238596124526574560202552168495961459598908583829769664072700810349872818765464041179564006834178,
  1389613385311162439600551500396050006791884734069318440731846003715631908673385426651975634539465865551985998523605964453423298968651434875246365224025341900762575835931936872205631708939207165227813457768406120413061787379785549286265580363202489055265887423173795715925953687484666468383202839618499595358291532271278882502369651059487094501278588920320840748270836972213569827166470307045439380577324617359530751801666307065255933494252793768840959194723767265345659341514484107021638903731690219922628639280037986029739710293724864564893394215613005711973659839542783171669612904396046823648166437544444874064642,
  379701166704732824416464479975525050333946004185679745968114380565075413895592419128302682361265602607540169114025307699107997645412407734464443926298440102022015337902171823188353798209540828438228898074192907677046036563673378136720720683096415611028029657185033007397328572815654664540382001414783687307888818264376094208482286769378690546774100063899527078665523169768467545355756572040534792988821125452366989641250808540742415902949908769590217046319602596935606147642101138532596089227654164408922410983965833851309523769635332664679927161876869995350067638675740618333142916765889884468710250597159390025474,
  2399514046249848114962131434595709050005120817487576631458017949196677225245164477007476285867509493843634837021486155690812325369217826787079482762568989054664624177909618519474440251033010400523562912439420433336459236839313710868457707987871112375155970091940665849889261443265595519864592424548968595708800728830667844961888029389905212604229348947839045042431860718334101307804143209599066561335379985000183897607847777569101427603964207351297618303860321076506174928654655126915523069227600646405306259563047697982422660234697718656098376894716773071153741673158650719193874408023200651651881406368057527505154,
  2147043214960572729223723297415214719296532082646163567149468218986488591712259892839563022082693433311362483046809513159671103251316288796896642638755048212249439740023326927560194779620407393419989540827654132548903638586756729096677584417574956747431905938508126574100469431901515647235577006833539331039967105009752266343583851108663215604455297024663268358038391431252361159008339432706765384332150608489628919633568149869247066847910574450023758882556201289695649073385405286040472383095960800981474100507291876487582100558182840480629978825851556588948132279127696496915084044267611278250883372565017986728706,
  379701167968595093391135775258592190957917220462855342610239635160867160947836879386544314564196063407766797170572067715536390422061410882553814113336321347757764118576754146147107578369698152025848765551351715972746651309907737554054094993845465562507354145419164240318527953224159947460695310870152176762738475512253049444933260050465592622883870878595424635996379862741165300709561224455715899372682422813118402834037030956631013141254288065811145283094780149493240753253928938780285504540961416067455812013448900720533027760128406311706994152463149094587893357940252607688434622537821618348640459248543408982786,
  999735600401641698367981469848141234724710518603262214444091601384362008238554648415804576548402281779128311326355878084531607721187511361296781829642592519550681498252319298520669648740443411073521687481918559435548154243251680041408993373195720853699805762773422485271560420334407719069195097444647318892347836942238964754658805441872702934553807516211295229616904608036045247465514466924694826297794592528188295731537881522186223360624721162508529123991837661681557803692530418928067004504612195069453645682587546842529190430345530988577704584650783969489950616976818509662061417833719655585491169202927699202,
  632183556572931094174669229215164709127986046922786652752910859013812420555859499087538847059226058682833031491971074187090546260989102213187315286048912651355584940050047740338297575424471046779801147335086825882127996189778241087078320336683093877011421549676866626535633263710592321750559697388910300221462285639013993263362062061633452172499492572281029498115726739517043779286486943927751365653047779922642387318329214604136865431461028651367188654369542169164129098342268157067426894350480427283831815090731723749943692195529739928073190070058118928846373958679636911171228474912869050912481309876026033177346,
  379726208372071402833982972975372689226957366642982203970791635709747525230579241273084145722622367199700853571519751108623746523163221681392178126878747971595620538169809337173350438206349056176391101263920525573273962534250898155317542563798560026016743815840262650492579274154845307117894389135602051161492387375765022220389089117695777908091073744197004623832523600514787348444377728192929995617710703968522403222653199248008351042914770059765614399818970690280755618616933496983790873412087373860002475188565154954489024056468234022770702858998989413449519114097987538541486846750447945833138419400551981781762,
  884664017875477828177787532367918338697582017401219708713096627529308801988028733942020857398738258097300791044194562922583660308614934608349656777994697458646408319892558184086485639223952371183028363382386891678610907162924202475017567559539941762425238635360471029705339371612601523474314873392195095388053054958956812498421931717883152212014256756526511863270553373391886920870329678122328699314232806284746739452042226469367155177297561701231424261061348702106157717533052530492274563150545013072156088619607660002603047404879037468824982587380119744529143496099603711474531341495795465652945827265575664102146,
  992030743309510551398548895270934783885494169164301293860953929540164186431149515322217646452598804057870172189417216706246020900613508146335028008061235033735249791911788019071163488260170856392694483610007806682005113254880099932861052909543405745407133525179808076870248454019053848806161532773968952939047798769034069538338781229658046062204562973879374518473630211112356400585766215304745560498514674454990986064672738432422299055573851634215256177070453559916155606124600970685884458037856876089636589660651846758127196250304182550922019516393838741093357517135253290395041922879693626209680200920765432578,
  379701166851693553042025356831196820430401110957853176766550834814580312686178206010192279191773502268353960683188615982941602349147395980751564090489133955132373162808768556084880660735104361679017210317549649725780541620220827397586892909198044860447290625186130954299289589215650111706848289257248834100173304096868421266011493239782383535021144532102567026983590932172697510645176060714655989535249244163453388090522618505432334909966137691581399642200135208046470679574423646711624332690977017497310857658801368130842592689880530535897584647535425646838965077229994450186697670766038331369145405036002659140866,
  632177776725052518385317542169327888626691695554278740532609097181389515360569716205666432696147773490778074864056639384276451942959435202312894558331677671657974041693268587555856684434217440609430288312723323763174308645928827696836748998823111499792731893788157212026446449698012133948826984552014765551353763120096347745751639886256533042555662238169133599769710075251943249614065092221604083312654920405647173945322820612135591274689739023936302334246231994215637054108513714610279668671824722173256235595248485438812287265711701268022572804231976144011560748647103467697264562513837908773315222336790560122114,
  992030537559108095625036350519658904195746925174662632104948463260281157593562699528442088856677368441046269189163543909985804089699819391920966456681096634996057559684627568643922268615467599477532080142524903087960330447901490630502194314585068762171506090755578414207707508837418788222896739039664374760809438845993346526220105982556267970759677062070448981924282574154210920877953516783555542685244069097527401708729955124515783981506934558384312822296567725392589623716731372702279759378298885769116527110879423408051737430383692680436585897695834397910646613122936468712970312342477412507580128440807981826,
  379710798305166142559986728731187923060317341979123653086562282770144380665397454865407155067474060957673811012032011002662445642309194909703488963637626408832062167009164937626226715287474614313801552531006337261402292070537960542505521777728750604895124678855405375049846821570838631118913414290718758601163396119232522498964276617829567869665958154091619288939341009975621226623713914929874493576469725756836108170507954641314482040680266615045106219799466274599322806604521269552546696941720633074094999379345157583460223363652996314490964614438007525590512136642442551918389679493267247250705423951098183556866,
  1642163192443844608673120729191295530457308382929893583729587776765087566248111667279091390646829044211858687398908459375663160238624432413993677398488198150703001751048895425230176287015397071427092305164532648036895431811750169546942823152695606495609275520442591319660776075462887539535963321196013624194669646340323425166629483129893428503740980314661655250920856271100471640954905613432364605166716230807475949903900414890875374542805319884526200566240798659298222703649145455562159385996391633718404829259008743187440770294152538192595612697129966815021401034871331478271885030199607213401353339925160611955458,
  884660165446927950526880821131445755750352029840729253743578875924757417803385898221281625892297955106551444198117271928939868206111754301692931887997564078077543793120322516735638759951175866615093680867244399427693410016645076916696406557478863622195231959893117226456358236260168371406429704760682845989950988585445370259686875298988395478622906128136941121609214210060329112300039383763978743689432696622344337304600811777209259454224544720664863544508113487407242399089772643393660690858896217231921295213598157494180378483765005577899251793624570636586773919653845679437336511607009943062296770178211020669698,
  379701166910477844592163965008031129515941686916678705456209915529393794299126055980378694930949575434900342189321240438628676988824352608450047043723703306020861512965119891321015416592101712063220030095797887325169045529566788271154070953615920470729537047677662311270408957551380251282258792635558082686380895304112695234760252207404552613199993783106634120998075451715832663463840084783189545418623274059871524236772328078200898818687161908972130809440418370299882055945894236284688746434801056086817630033780793526236755021382849138951746128626737443402602895315018745490759334932262053818461034401964132270082,
  1022850524408899675881920073452692490795064744454923435665506768081911169142236168365427969653774324773653519969253734869566332294354421373245667652362707358825999640090802662353762212842299561614999175336164792584779100359152703044808665866831734375608452131722570748359944723834603626100928061799548067508786014112592247250383221069687876739759143092078524878176275932569998015477236610230479098829002147323802616721025145975326065399290272718205922505119147127161258724873226355853964713698205371227398792329741311890676399909959120462440030844607994803155650292359990323746400658860692424811333588920077254658,
  992030537567180889570335835417877197059995995204576043559154444900352862252002914477855255545718016941199622070249297837693218838491578509944926759088370979830944686536416809317491770915199061723637894354386876162999727407261558390127902929281860606777969410372009879408199687163855345165542723051446046523940856009215976771416286167407070780481502419402559100773932852861029292966290725831130079840109082379966332734238595578689832948092065784117686531919388346744128639307948991891278561660355908277236323700351048057346365291153923448905947886003328808730369634682466693545261117486153708202422416481726890754,
  379714650410402416476408415313720899577348543456087833110477387065090315792893409573197617610187829038918246251421460851266132137874518276796016892519204307831733338310413143810498031724235885652879316456961212887566244909745474079621969666223657293012326709045715761501862621550559305705757043890424549020157701159307234259471976496290140651326921717821836373892344862186549070720654221428645898999171859756875651458194832390807023528779511397602535534191914597093488869087988900314237156546231589519431805573943491503267825529535669516395214814343838437873698261922674171695266466070417111751556183676415968937730,
  2147062477485403867359745918769009816716886368940700954693331493299008566913359494458087037708316179692908453802617290873276914520673468021808970541049526881184049552102443014012778201365870997553009018079200717348218331400388701670552298915073269364769297924661185963082469883978747494518443098603949783357085335407086460151837495136840985647053242214649996841118641027651890645413289609130136578299394799508924641715057296437144870543460641809821546200397590303335199020936987734638596568482530752657200821107135678017245664645562257925772346371579566275278487737339566826044362153389949259730159020596537304679682,
  632183557160770870735217655033266715058713009907292477594322783238406151485402533935298627884878654347907834458798420897670818817325717839948395051722490095692525746785535512701836110068686447202736241581298010870090895087685116792015968326795710036214361743973369459846364380526742741395108494790874600895568298703550979967533371049061549723254831331981023264188906649368188423956534368506566408676666340862379773425805608331677890248369192640652096622710398180927397964623958228243413890127521350763128933379198206714555615099716260579542445667344365926759440034671547073125442377614692288860040834872992505922306,
  379733912847073262789583485666857098853585917320119493821094718644881003149372188324167368131093807273312690028550225579154630529200154428609931596719678998149699880002438037659652301879188666569826261575132420263253976491098551081333413709859256709004018410001629060459856874721576218218365201722037812657664302760233079399795964860740124629065344037105509286276801922257126537183683493511004305271454214211509528826753529131346494795629908550181770562506442823650474667600432773358721345945774351032297967969904040374043809532028405530969910615616707291206513203791072864037756980842437975716215126490253166251266,
  8963915535703229653356506704535406426059060389584689510645316873355711540661062148038019229327169771026843467439787088804889614486575901376410641319905566855103869341564838319912913869245757257860693006336427207498432369406370514327277900988008294397612445461783529153031097226958792976534578906365477259768226024563043340830523931328372937201309033213226807957248091354845676956443477840319134397280664177580348641286232158676171205274960972630271127500725486425963928844479024396932340869303545369018710170411397080286806744916416875764316089354769377212186337086800032071028402281003737018045986702559760292642818,
  8458958463763155969594262291448387621640006986267423342362918819167077956301154928034549200464687792342123765519176036744036834354625550639868086203675568305120885290251847194241486036037145652802810651455799932987744852360380827441358237022795598134662260903223529254813206797854804334363711345397060248146849259823746431478525831083716692435780095433817557553516363505596397013253740591722205255730939834664317823073042412232723782220767991392554307324935671347691571429260481255290701774662051547853458184474195953153267636054322667734349700892601487087135395647939148732865583540253495486114618963050988067488514,
  379757027918039007490528135822313678616950840668300299112398218478860946154897494478214150769705877385660057977812943030656264868429907350327933834707194094762118883291447865119516549568766525902220116307301656504050606996700926632590651086859381580585486945972059651678756836362272054090483719138109012758190727326711718358073704906635458973780236956197968811319431412727559786951762626384791112022157126131281180574376536093709418634813872790616868165742750166988710149462913018714428424150114879831445716378296057524846074762086995707042616585057602754406039264328351087478399847648531061930734482830915081995522,
  632191260430702377215829270139077029552913488169198890740717886803689180086936530175097548228873665622048780311863938946172030424634488643532181104153404523192814732817943418336041583416709354398016365320469604098127825071576323847418276301660849364621350688104006097514181034996032429569806025238322732662846681230900554891817775160061266814013106499859822126005132302023986658014812945961889017372805569967915321540019446053301763028378220378861205174779177306688044440543851768599663911523632512435638496987781893197231660397243216051029784378174761788266328934184388260521194939128261781980944481775852368037634,
  1642089995419634801374277847658355589214519215059493379945869826602532305236924841176448738621807470701965804299811112562724661440400532111713146384850892860418941402951158800828044266112800401068230815170557612819538102896874426021159490152529239904593277748437818760634022563897031469191626824190212165456554249360117527650884709619694268307248813088374154336153759135994572028067479017632790549212964380136846012090077025844716645162174524938598473888987827133565815432634221219061535401517872560965543367158316179485898347445014376176908380442497879679157061481960593600835077358461016448426870198880114940445442,
  379710797923068247289051446668541320869723162349971246856996711698111039699690916762780769076934454299487300973103502589096607054406855692085734688448058063564042765153328323131642555560091983630316010664157798389727944290977356436226595524456488894008915363394719977643845402367303542736645456612514464137286954959398347846535637840669109900650605697569906205910086148367322260379581623546994801355238951860135029196973630436020896227646718053392370665071677473337786381455480571438165785984007568089147888919742102387004498217536449169334109612976953289053832353376802604591286561177751870197182624393440729890818,
  884654386657142405038308477745269617239080206850076878901353930327887962699353022893285786158433457000986343078974925016923089183703148350383907499916979078284397903850859292619036967582743487997542668515125288950610670484560342514094751450456544678254303782297125015686313061847495604670539038401662509100003225582760357523099086948775621855929186301073804797184042855713699507623574642031058116870478736989679875549123502685660323542707477267006993444379698678679290115034902824809246387171086429863369303191962693342835296314969472081525849227223452459346135450504488913933130777134006145180468357115700276520194,
  992030684530600815992590553519519859233286714974036282006358732795772698379620913138083302940663929416341851240242913497443974429065357799995118037049480523837565972223561177744156360996148881333016104814900651398461915734157618994380130891238329266166508619536943197004598456679707169721345398486581824113108243775510260160257484518625939771684226871245031990382969146599645755222619652867248545508375243695834631467709454545577853098663848450853184025638858886378902840975365981686295122049533120252023945325170119734996467150297810529926378192371235318614066028423282860800309108661814757250083258006904111874,
  379818669890404504888665041656408114011331613069515154995879515868630558160851159450300895998181979054612521176205152443885206442375796028389423700500901818300065326837322229577120947098924786676352177679177103572331541685436331729275641277552022437149366906575410429638473645491666961185042724507770559378213820127887164748235011047416242012599699040760704573648069588655666213729198355435726184953238718016793268545000770745143896037826127980636947169810268672253563007920379206237242823688656366267723647254793570346798435073984704242644830390150869385584399018767833056621873005155146927900908704614177923279106,
  6691660718700184218468339116025589243261259119871081815149117691277481744602877494726731525813403671916851364522518106084111201578043814163502392445044146105143395606721566280698604515546094919758076164162392307891064445108951445377000468669250633941451026608885393952848680572576565744866626495852499820289419899625531852304263555020895748630786895416906440330574828203202824714438952445075368062779425873771179066403012776584696995398428767624314532698285649281799169196107899094313371940522483222355222717525020377521778281281618235121231200566655797257685270503217639752342421511701251092079172665628298850729986,
  1389613387251044062335931213526148623316598962768255552311634783875477724324135704813631430138196214587394289752671120666947015995476401097981957370882033666004922979052632115924798167718054491326830453899226585563662958551392080556044941371433985029368763532721616520710158261935791165574505050540619056235225866593618640985079504296491481889365587701200953194339333285442967586409345469901171392247640528891421815772301587923921295150163523147697017558189978316140101463537570235066866937691381107213864727430987672881769383716036578849117877141911875673629644395820673722259861472855048730328521207312611459334914,
  379701166704732824033242660295795123279772518774852124998827271390206302358968979487023181529262952570391659791587706123462428538702357476274519742308967617162754330234392277706030087803296413997352224405861864945062779068889627025282222105184018836176517905844963753209721790057142452959979692489151065849251330176001477426075782784961388430055667937470259691217097064683952399324795444104341809088706157522168087967405855039377718077554549234688875523675408301492828172171937262405357532864806017802806158455771514234484117622065295306457204435286851449539741118123922474194187566296994041775213540918288078471170,
  1115310220431653026776974653645426374796537508975191366296516300974974113884915863679416012409300502907876539240252854138964740708461427637710484416855313059255201036167286608531958067473719284504596654752687422992586584017441684451917313262796271057359792578709818321942019679926403316273623149592693643803169323903951141393442196586948556806524513241838384484206785228812497896104705983532492428871013165361604672501883117659856739727147891141106165257998017390374139999905248042401549512157568195691948569399143586921630230229334252592161222066394158601786047454056855962225958063263860441811107557548522341634,
  632183556279006496764590180422450816559075903412101061736240665017845330553472659476931595185052534952309405724831256948459188005028256399356603044823972977980858890428864763386734186713100537990090686374145601085561201221909973619448187728963661479589884769444379503192364564689145683297317536359903082406453471586438954685046043692106802638755099321891891386357227589984369959516906051907439384915120286360208283211800695204639631178811983392783290082000171663357689659639542260156184665848112533382336383468945608534462456839638025886734745927280669408798753953171699135415739944540195854853847636737635884598018,
  379701166910477844954868138638907267432448610561608998912715152132933566050539438380826969551718816000313429953470868499998710915849309222083214393941911377527050111838101474919390801198196480090131136120515993538172117479191365963329618630109402780935794772077353647303436102379379918406860275530988016403448130251418423332005761709178515494860226377459975009277482534308267405059113257363326738271332996288985898624298648095528124278527564180912843622954799782564682934692211674222873668428057010452529540970213275765397880882390049509434687691596207644373975966561613810834219556707276021601736581433268019268354,
  995883113099315034020615388200630045083740174810840659459872432673401423475720866878400866624070965897701082410645393483199325360114981333878614493354297034890553967507293519538262683465524352441547360691457869434344783570068420407001797438219560431746497711945940508205157299661895057075118551762098727210239149408731743949552809991705051867643499097650052422769187763740638448481231425794204751550546533825356259158878042703670088396715899568005392194809554262631223323651155908343569434905905335219419995257125919403161025804385525400003183278081136704328256330893142844130076326724650185607609868355801055234,
  2904473045139021461244396426478133413778812502970649808944410567839912313045521949494622636074905729198761840605932488065648619113052753198780613771368566285321662436557883462101661269419848746268212284029738416796333089971782119102805490060621469248631678447110061179982719700811417384584091472412195935325800821141233523714060181675213355574885631355201207131824348074740856985453246416869280263288721257079723280418027692304599877753167714302524553407681436350510621134292883282780441160933712430631018179400951333846477590479817958136563051481790288674354373939063048316416080640804672780277309976141435309785858,
  379714650557363145437297181932414294837972970299810484208779345212236669151452136934796981335404737994441999087223658703162074561340971002137786393254171264157825703888067545862009536214380240222740695497800978582251845270915024409087217873272397269424979550294331820471925741639170042554089423807915842998249761019292882741866649220468663625651026996006784516839449207322219588703162980263226186425780405726869588429935311653436880861852193591369744048677427609604724148910780991551055992418732969203000167777272152943682139179466878117936101340857614039893111935524656457772086320848620960391807524218576960619778,
  632198965405366230869257667655576988544293212803508971430372459790935409480819868900946945579410959569987690030795179492616474376516849277923905165325619410298605066290019872937228976239023608199792317925740237183588658219846233397691415349230388305432894609962731021983954233232992509368436978998628358506915263320928018841533743492635444213461782129658357124787078369566883902713187397468989845072062589954541677525692445181936574494009491623366950434593423439314137327475431343029635910464465872465442976006886896865175874570047734814901871506926072335865178208518780819671132922773992899300263971134821252595714,
  992031389931336267225329925463695045699289956762419898593630230541320813963817182767693738420330183240588326632096458264153372228492651399915575791537531387650582751150305455287077347467736116419366223770398679610298720925221753163530974497766933278393591136956051206847344755379279254080980295623841215434284989366429389688244400295323616832940693350114754307324048244944011883596862690026552363945048984519761863338790978436574160743472222951905143851155487344789649611937158829523384370384563995402131737916836451762573459978851765513160065379334881244012836824318533432220532384064694282740995765449309422338,
  379710797923068247247994225976367855052251310079479068723211164462192158705078735481359468035589173850728383482443220774914479155426674923901556801675562408202713831423938990626877777291740608143344622966906082086081957940587852586706192734868406176912278056423354734991456671948958274563339225066899953494374816365136398434042179885958555065452130382390397852723279290275798844486174079482916460064449873107463992409531972400711166112668154326320433667855189739178957782777336619698148146587256627401265079026440789119732878884033023443182746853917438764202674221224675265681392082924695354893311406436545972011010,
  1389607606521390797257116512681618749093712794362610972777683830939687449391996096059096577711579863943693273923424723284813395091513335552584577230899183416793833460953786456461783924898024591339020566598887734515732101239141461075830990520813210316446882639538521671519435681541150472094217974723921326011157284377316342685849261844948525487702857340788882706185692429178478082656654337225819170184899237299405206432198756540396407395026575109867440596842660214261805617428340166928133677829721212199922929730156761956480464353958748458627764143614809328409109436628901498997184099026969723679046016293216515661570,
  992030684523424999145351395970956998428599369257420342975790301352391673786324637250255183203447887708339228030595096397271638759256993888100772961645572707161179747630371330527342925186026444656748575697905048354130367167007720020680030483437743522923684735735271551223860748403527434398825032686169105748243314400755995595161772795378538378091174078492362704772975343791157086985424713611339499024896923985146948764990972492060856771793085524564601535772529704366677087695543176925693235791857034227613779161668513438858609303938576329740636137092514281158146238156970875507153066927993544532541299852063146754,
  379726209841678692785028555149641330961870881221328729945562054527308001901171810283500302761194155100319021137440492368546420391608320072485496538051767484905201245252947251622616103388623231190004426361103783212943854844674006964352506526156250091522849347742542346402770725402430121647647374974344778713363549428579340044963246914667310906105478365845486482169320956842747414827163040145934042702654114847109108677220031298285322357012839573616021500059653264687243404519067922472394319437992455457440663460379554018785410389782542971536705021505998532280381594040583685695807438344487616455446271239463859519490,
  7449059728597862598046197848087665309054213138776032287511057292102351576996475441609357065301057680986738883613719347560555656484612616806064005425465158554644439186406218890721584536097426074197244375517520472352979111902038625910061243462583057353867321231715053042962354056210629525965720210822316185971954735767163447804367918441639686054326510701419471045305168513164999593441849075557063538411208555646154827726338215677064745710257757504290816478493020937438539355796309114961959281276608932827287233429035692232811105406402316783546032377459087716231476639233052489851027764775727740576874560821743986018050,
  992031213579358450212200925639379660172548695962986823526853342999536419872080269884538745589412851547422540939592647917950068503605785785087795013891795032015339952423974745375964983552378671293544599790281108022810514877696059691522056837101406544120204960139808223007551249379282421448306310640969116732067426257348635327010460801941679964118593288942462671244961973020559180904919143983017365775541488674894497592740526149867397683642097689653477056018547810497822414180307505001781477077003010297912957095849821423564937558422769263619585478195486768651973894234961736545741957426916435937840761252868129538,
  379701167028046427822464798257000044795698697364541944850383095830015919193485102846995796051051513891634946813106367264674753539151065224917943001781041363654883927450605046778018762183703845394901767413122855094238665391697410667262051449235626566379223857739963948222886539051717062347352342835348723704224173617280290024875190070055419021541388615079726336436585008650357747290584024998061603394314291223969093093518409279821128822399378632745769537804567773925425763959318244151320031998742107011110038847135149462781079480028500091828403215431476767894748677991188079939892008588208759097426683344777013001986,
  884899019602862153615970316398944280389387476781111798957551704207526531832824227035842230203580020493697330025376289400580898279822880322558332241652141037007673556048185313619389974008995079121475178545054160186138940436237708057481453316605649681505291540421081186136971297948984092002651420459722847788680904315881900666860185774308459487355646042566238023408906758890486101474775069896474842464764287262184816609078645699655264784211799557297086733020023018387718227619212792843512148923323838211947389167514778700375119944577657668800577230564623296059843692047168553780488570715789715200347319625263203091714,
  632183555573594997588088200733798097750685378587626785820698661591992413177804898625807660959327407916454304418447448414456826986131078616672958860400472393216485769297927793136675914882851574750792455201603652957967082101471286722182351263729758583320213959319936227222582783871282446674875015170198839213673852850908440425995748360185835905076590462724188314442515152739649754402530723731705811179532896479116956163529529617170794202901236746332218111575720916331791744885817779465834395887959059026172502050920982903609245123610251295006146251070336670863100267585580883152001818567642754902416323676886716777218,
  379722355767168650416330287753264079130571405832244512513177116058015129857400844198629271011611748052576156472583619386930715611430892010703711487647621488261858431217709204032333732906885134365311550838291089729482927505572856483978541646107774022863225055481037606512784536849373633095981762731040408456361816522325580241322009025861321864495124335256015393848651760000659918912846012228508556645115446619951670789212434562697249247928916242086690695843675352295248126269602971349168391289930656524432807891188258736358171928253782182550515958713971997549388414202911504472482972074065364723967272608973002521858,
  1642093847671829562657403267302431516125185716622223736280608942457897596692612203099375802004524676865162193303597522652371192708634272026950896384343195262808316385281987580945617819251332977483599027539892440242515310760206484671853525936591198908806629554650507372372200006666331358266041319051200671861016160354819899456920625021080286430464069240146602457481780655199493289009470346456251129054266188506751789175770850185582474668687912473689383831559974798800501374607851576560945698881371746614371233447845114512680003369053218654619940234758217117668536029704636529108647215551449737262260150603496430899458,
  2147043214960553444215964374272120459755876503004255309060796034565098846778084349792400786475140467823133199966426403805253271333767133164420454584132686393065290225335039161317207318802189210126912935949191126442253180400728790340387618046473236199542621122488543326179225412054380240070242875544997722079829496024887249862228351278141760540281190478915394728154607997573346457760518900252238253187806805736019140793952858766330951697261379981401200996111704669348106638895721324646673479102375828485918918648806087108232670250243609882978171155350626130189067666307578568589568832523203680696335279080671629411074,
  379737765481368161054166471064041325862253023725686930787729819699460759578358168923550737506606219034713953425859684770445118002095142306590878568575424392934310403537005053136940075389072873668793993963576204623869937593813677954080020927170453646687375690077661555636302373695146589804494492107283323124929358127037707068513531598722122779644749972452756353495338143417739409656226231922458543071007714598229016141273396581491038146212580326479113752462812871872527742448581858884579900537959230657880089017299612187513227778911298671974389818247894716830856231076789028872373832891711227049867142907613522560258,
  632210522867365599511028508383248385048754100667446509732264348452840928641622015769494042808694767369008374872019529385872060025545898318517759779668288393688592737495580315161171503159764689950774738305870689596395942041967710961718063478191862999036491626958808580763760121565324554373339122896143649363981135647008533688043658828232429246080058844545846995186802761605495044159605255953903939230032179997274703151162045948859364422521041430739948091103522106821604774661204564124575582866959829210264305231010944206027771414386908882857577442738660139944940654339534207164841606613249162776571617294123161223170,
  884660165299969463974541807204952175947705410268244086093098230381248982743990847287875081494979214035785399461827519680426641651911982354788032172443485621846513438716525317815034539983770439189471761210575297172689040739097112756858661296770531527628054837304577769958936436927046197701572368843802583132590543379571750649515950911877097655756766140876033398837131405069159061490732346954842075795320044970756632869014647441009120622844174810400157427741228339461261245081271080657105043446083013612692384996946915869492606770927734930176896910035333454031175712207561531783181584948928304395476699087751251886850,
  379710798128813267765861442652782769325430712677831272223538299459726226474415840937518796864341855290835440516626517376944528856006746879168762449762762186647325007772901831513879551914791275401192593547298361017459581104264365870465981335292181765221525069072664342464434420591990928366495791542633972303626473539818121959866662317234895791287684214897600714809285884408029484640618104875846277586379424736588448059817040049439212136931607924077535440346565271371725089128661114049316035347590608037720689351369643482842435019018890439330786084891358503938280294953216215178868821471164763134226174113457920671746,
  409180106163309202289377860731271596959955390920107410305964850614344601122184893499384649189580500250280838512964896847553159239949366505544093928194]

private def phiTab (x : ℕ) : ℕ :=
  (phiChunks[x/256]?.getD 0 >>> (15 * (x%256) + 0)) &&& 32767
private def lpfTab (x : ℕ) : ℕ :=
  (factorChunks[x/256]?.getD 0 >>> (8 * (x%256) + 0)) &&& 255
private def checkPhiEntry (x : ℕ) : Bool :=
  if x == 0 || 18750 < x then true
  else if x == 1 then phiTab 1 == 1
  else
    let p := lpfTab x
    if p == 0 then
      2 ≤ x && !(SMALL_PRIMES.any fun d => d < x && x % d == 0) && phiTab x == x - 1
    else
      p ∈ SMALL_PRIMES && p < x && x % p == 0 &&
        let q := x / p
        phiTab x == (if q % p == 0 then p * phiTab q else (p - 1) * phiTab q)

private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

private lemma checkTree_sound (f : ℕ → Bool) (d lo : ℕ) (h : checkTree f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have heq : x = lo := by omega
    subst heq
    exact h
  | succ d ih =>
    intro x h1 h2
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by rw [pow_succ] at h2; omega)

private lemma bothTrue {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by simp [ha, hb]
private def checkPhiTile_8_0 : checkTree checkPhiEntry 8 0 = true := by decide +kernel
private def checkPhiTile_8_1 : checkTree checkPhiEntry 8 256 = true := by decide +kernel
private def checkPhiTile_8_2 : checkTree checkPhiEntry 8 512 = true := by decide +kernel
private def checkPhiTile_8_3 : checkTree checkPhiEntry 8 768 = true := by decide +kernel
private def checkPhiTile_8_4 : checkTree checkPhiEntry 8 1024 = true := by decide +kernel
private def checkPhiTile_8_5 : checkTree checkPhiEntry 8 1280 = true := by decide +kernel
private def checkPhiTile_8_6 : checkTree checkPhiEntry 8 1536 = true := by decide +kernel
private def checkPhiTile_8_7 : checkTree checkPhiEntry 8 1792 = true := by decide +kernel
private def checkPhiTile_8_8 : checkTree checkPhiEntry 8 2048 = true := by decide +kernel
private def checkPhiTile_8_9 : checkTree checkPhiEntry 8 2304 = true := by decide +kernel
private def checkPhiTile_8_10 : checkTree checkPhiEntry 8 2560 = true := by decide +kernel
private def checkPhiTile_8_11 : checkTree checkPhiEntry 8 2816 = true := by decide +kernel
private def checkPhiTile_8_12 : checkTree checkPhiEntry 8 3072 = true := by decide +kernel
private def checkPhiTile_8_13 : checkTree checkPhiEntry 8 3328 = true := by decide +kernel
private def checkPhiTile_8_14 : checkTree checkPhiEntry 8 3584 = true := by decide +kernel
private def checkPhiTile_8_15 : checkTree checkPhiEntry 8 3840 = true := by decide +kernel
private def checkPhiTile_8_16 : checkTree checkPhiEntry 8 4096 = true := by decide +kernel
private def checkPhiTile_8_17 : checkTree checkPhiEntry 8 4352 = true := by decide +kernel
private def checkPhiTile_8_18 : checkTree checkPhiEntry 8 4608 = true := by decide +kernel
private def checkPhiTile_8_19 : checkTree checkPhiEntry 8 4864 = true := by decide +kernel
private def checkPhiTile_8_20 : checkTree checkPhiEntry 8 5120 = true := by decide +kernel
private def checkPhiTile_8_21 : checkTree checkPhiEntry 8 5376 = true := by decide +kernel
private def checkPhiTile_8_22 : checkTree checkPhiEntry 8 5632 = true := by decide +kernel
private def checkPhiTile_8_23 : checkTree checkPhiEntry 8 5888 = true := by decide +kernel
private def checkPhiTile_8_24 : checkTree checkPhiEntry 8 6144 = true := by decide +kernel
private def checkPhiTile_8_25 : checkTree checkPhiEntry 8 6400 = true := by decide +kernel
private def checkPhiTile_8_26 : checkTree checkPhiEntry 8 6656 = true := by decide +kernel
private def checkPhiTile_8_27 : checkTree checkPhiEntry 8 6912 = true := by decide +kernel
private def checkPhiTile_8_28 : checkTree checkPhiEntry 8 7168 = true := by decide +kernel
private def checkPhiTile_8_29 : checkTree checkPhiEntry 8 7424 = true := by decide +kernel
private def checkPhiTile_8_30 : checkTree checkPhiEntry 8 7680 = true := by decide +kernel
private def checkPhiTile_8_31 : checkTree checkPhiEntry 8 7936 = true := by decide +kernel
private def checkPhiTile_8_32 : checkTree checkPhiEntry 8 8192 = true := by decide +kernel
private def checkPhiTile_8_33 : checkTree checkPhiEntry 8 8448 = true := by decide +kernel
private def checkPhiTile_8_34 : checkTree checkPhiEntry 8 8704 = true := by decide +kernel
private def checkPhiTile_8_35 : checkTree checkPhiEntry 8 8960 = true := by decide +kernel
private def checkPhiTile_8_36 : checkTree checkPhiEntry 8 9216 = true := by decide +kernel
private def checkPhiTile_8_37 : checkTree checkPhiEntry 8 9472 = true := by decide +kernel
private def checkPhiTile_8_38 : checkTree checkPhiEntry 8 9728 = true := by decide +kernel
private def checkPhiTile_8_39 : checkTree checkPhiEntry 8 9984 = true := by decide +kernel
private def checkPhiTile_8_40 : checkTree checkPhiEntry 8 10240 = true := by decide +kernel
private def checkPhiTile_8_41 : checkTree checkPhiEntry 8 10496 = true := by decide +kernel
private def checkPhiTile_8_42 : checkTree checkPhiEntry 8 10752 = true := by decide +kernel
private def checkPhiTile_8_43 : checkTree checkPhiEntry 8 11008 = true := by decide +kernel
private def checkPhiTile_8_44 : checkTree checkPhiEntry 8 11264 = true := by decide +kernel
private def checkPhiTile_8_45 : checkTree checkPhiEntry 8 11520 = true := by decide +kernel
private def checkPhiTile_8_46 : checkTree checkPhiEntry 8 11776 = true := by decide +kernel
private def checkPhiTile_8_47 : checkTree checkPhiEntry 8 12032 = true := by decide +kernel
private def checkPhiTile_8_48 : checkTree checkPhiEntry 8 12288 = true := by decide +kernel
private def checkPhiTile_8_49 : checkTree checkPhiEntry 8 12544 = true := by decide +kernel
private def checkPhiTile_8_50 : checkTree checkPhiEntry 8 12800 = true := by decide +kernel
private def checkPhiTile_8_51 : checkTree checkPhiEntry 8 13056 = true := by decide +kernel
private def checkPhiTile_8_52 : checkTree checkPhiEntry 8 13312 = true := by decide +kernel
private def checkPhiTile_8_53 : checkTree checkPhiEntry 8 13568 = true := by decide +kernel
private def checkPhiTile_8_54 : checkTree checkPhiEntry 8 13824 = true := by decide +kernel
private def checkPhiTile_8_55 : checkTree checkPhiEntry 8 14080 = true := by decide +kernel
private def checkPhiTile_8_56 : checkTree checkPhiEntry 8 14336 = true := by decide +kernel
private def checkPhiTile_8_57 : checkTree checkPhiEntry 8 14592 = true := by decide +kernel
private def checkPhiTile_8_58 : checkTree checkPhiEntry 8 14848 = true := by decide +kernel
private def checkPhiTile_8_59 : checkTree checkPhiEntry 8 15104 = true := by decide +kernel
private def checkPhiTile_8_60 : checkTree checkPhiEntry 8 15360 = true := by decide +kernel
private def checkPhiTile_8_61 : checkTree checkPhiEntry 8 15616 = true := by decide +kernel
private def checkPhiTile_8_62 : checkTree checkPhiEntry 8 15872 = true := by decide +kernel
private def checkPhiTile_8_63 : checkTree checkPhiEntry 8 16128 = true := by decide +kernel
private def checkPhiTile_8_64 : checkTree checkPhiEntry 8 16384 = true := by decide +kernel
private def checkPhiTile_8_65 : checkTree checkPhiEntry 8 16640 = true := by decide +kernel
private def checkPhiTile_8_66 : checkTree checkPhiEntry 8 16896 = true := by decide +kernel
private def checkPhiTile_8_67 : checkTree checkPhiEntry 8 17152 = true := by decide +kernel
private def checkPhiTile_8_68 : checkTree checkPhiEntry 8 17408 = true := by decide +kernel
private def checkPhiTile_8_69 : checkTree checkPhiEntry 8 17664 = true := by decide +kernel
private def checkPhiTile_8_70 : checkTree checkPhiEntry 8 17920 = true := by decide +kernel
private def checkPhiTile_8_71 : checkTree checkPhiEntry 8 18176 = true := by decide +kernel
private def checkPhiTile_8_72 : checkTree checkPhiEntry 8 18432 = true := by decide +kernel
private def checkPhiTile_8_73 : checkTree checkPhiEntry 8 18688 = true := by decide +kernel
private def checkPhiTile_8_74 : checkTree checkPhiEntry 8 18944 = true := by decide +kernel
private def checkPhiTile_8_75 : checkTree checkPhiEntry 8 19200 = true := by decide +kernel
private def checkPhiTile_8_76 : checkTree checkPhiEntry 8 19456 = true := by decide +kernel
private def checkPhiTile_8_77 : checkTree checkPhiEntry 8 19712 = true := by decide +kernel
private def checkPhiTile_8_78 : checkTree checkPhiEntry 8 19968 = true := by decide +kernel
private def checkPhiTile_8_79 : checkTree checkPhiEntry 8 20224 = true := by decide +kernel
private def checkPhiTile_8_80 : checkTree checkPhiEntry 8 20480 = true := by decide +kernel
private def checkPhiTile_8_81 : checkTree checkPhiEntry 8 20736 = true := by decide +kernel
private def checkPhiTile_8_82 : checkTree checkPhiEntry 8 20992 = true := by decide +kernel
private def checkPhiTile_8_83 : checkTree checkPhiEntry 8 21248 = true := by decide +kernel
private def checkPhiTile_8_84 : checkTree checkPhiEntry 8 21504 = true := by decide +kernel
private def checkPhiTile_8_85 : checkTree checkPhiEntry 8 21760 = true := by decide +kernel
private def checkPhiTile_8_86 : checkTree checkPhiEntry 8 22016 = true := by decide +kernel
private def checkPhiTile_8_87 : checkTree checkPhiEntry 8 22272 = true := by decide +kernel
private def checkPhiTile_8_88 : checkTree checkPhiEntry 8 22528 = true := by decide +kernel
private def checkPhiTile_8_89 : checkTree checkPhiEntry 8 22784 = true := by decide +kernel
private def checkPhiTile_8_90 : checkTree checkPhiEntry 8 23040 = true := by decide +kernel
private def checkPhiTile_8_91 : checkTree checkPhiEntry 8 23296 = true := by decide +kernel
private def checkPhiTile_8_92 : checkTree checkPhiEntry 8 23552 = true := by decide +kernel
private def checkPhiTile_8_93 : checkTree checkPhiEntry 8 23808 = true := by decide +kernel
private def checkPhiTile_8_94 : checkTree checkPhiEntry 8 24064 = true := by decide +kernel
private def checkPhiTile_8_95 : checkTree checkPhiEntry 8 24320 = true := by decide +kernel
private def checkPhiTile_8_96 : checkTree checkPhiEntry 8 24576 = true := by decide +kernel
private def checkPhiTile_8_97 : checkTree checkPhiEntry 8 24832 = true := by decide +kernel
private def checkPhiTile_8_98 : checkTree checkPhiEntry 8 25088 = true := by decide +kernel
private def checkPhiTile_8_99 : checkTree checkPhiEntry 8 25344 = true := by decide +kernel
private def checkPhiTile_8_100 : checkTree checkPhiEntry 8 25600 = true := by decide +kernel
private def checkPhiTile_8_101 : checkTree checkPhiEntry 8 25856 = true := by decide +kernel
private def checkPhiTile_8_102 : checkTree checkPhiEntry 8 26112 = true := by decide +kernel
private def checkPhiTile_8_103 : checkTree checkPhiEntry 8 26368 = true := by decide +kernel
private def checkPhiTile_8_104 : checkTree checkPhiEntry 8 26624 = true := by decide +kernel
private def checkPhiTile_8_105 : checkTree checkPhiEntry 8 26880 = true := by decide +kernel
private def checkPhiTile_8_106 : checkTree checkPhiEntry 8 27136 = true := by decide +kernel
private def checkPhiTile_8_107 : checkTree checkPhiEntry 8 27392 = true := by decide +kernel
private def checkPhiTile_8_108 : checkTree checkPhiEntry 8 27648 = true := by decide +kernel
private def checkPhiTile_8_109 : checkTree checkPhiEntry 8 27904 = true := by decide +kernel
private def checkPhiTile_8_110 : checkTree checkPhiEntry 8 28160 = true := by decide +kernel
private def checkPhiTile_8_111 : checkTree checkPhiEntry 8 28416 = true := by decide +kernel
private def checkPhiTile_8_112 : checkTree checkPhiEntry 8 28672 = true := by decide +kernel
private def checkPhiTile_8_113 : checkTree checkPhiEntry 8 28928 = true := by decide +kernel
private def checkPhiTile_8_114 : checkTree checkPhiEntry 8 29184 = true := by decide +kernel
private def checkPhiTile_8_115 : checkTree checkPhiEntry 8 29440 = true := by decide +kernel
private def checkPhiTile_8_116 : checkTree checkPhiEntry 8 29696 = true := by decide +kernel
private def checkPhiTile_8_117 : checkTree checkPhiEntry 8 29952 = true := by decide +kernel
private def checkPhiTile_8_118 : checkTree checkPhiEntry 8 30208 = true := by decide +kernel
private def checkPhiTile_8_119 : checkTree checkPhiEntry 8 30464 = true := by decide +kernel
private def checkPhiTile_8_120 : checkTree checkPhiEntry 8 30720 = true := by decide +kernel
private def checkPhiTile_8_121 : checkTree checkPhiEntry 8 30976 = true := by decide +kernel
private def checkPhiTile_8_122 : checkTree checkPhiEntry 8 31232 = true := by decide +kernel
private def checkPhiTile_8_123 : checkTree checkPhiEntry 8 31488 = true := by decide +kernel
private def checkPhiTile_8_124 : checkTree checkPhiEntry 8 31744 = true := by decide +kernel
private def checkPhiTile_8_125 : checkTree checkPhiEntry 8 32000 = true := by decide +kernel
private def checkPhiTile_8_126 : checkTree checkPhiEntry 8 32256 = true := by decide +kernel
private def checkPhiTile_8_127 : checkTree checkPhiEntry 8 32512 = true := by decide +kernel
private def checkPhiTile_9_0 : checkTree checkPhiEntry 9 0 = true := bothTrue checkPhiTile_8_0 checkPhiTile_8_1
private def checkPhiTile_9_1 : checkTree checkPhiEntry 9 512 = true := bothTrue checkPhiTile_8_2 checkPhiTile_8_3
private def checkPhiTile_9_2 : checkTree checkPhiEntry 9 1024 = true := bothTrue checkPhiTile_8_4 checkPhiTile_8_5
private def checkPhiTile_9_3 : checkTree checkPhiEntry 9 1536 = true := bothTrue checkPhiTile_8_6 checkPhiTile_8_7
private def checkPhiTile_9_4 : checkTree checkPhiEntry 9 2048 = true := bothTrue checkPhiTile_8_8 checkPhiTile_8_9
private def checkPhiTile_9_5 : checkTree checkPhiEntry 9 2560 = true := bothTrue checkPhiTile_8_10 checkPhiTile_8_11
private def checkPhiTile_9_6 : checkTree checkPhiEntry 9 3072 = true := bothTrue checkPhiTile_8_12 checkPhiTile_8_13
private def checkPhiTile_9_7 : checkTree checkPhiEntry 9 3584 = true := bothTrue checkPhiTile_8_14 checkPhiTile_8_15
private def checkPhiTile_9_8 : checkTree checkPhiEntry 9 4096 = true := bothTrue checkPhiTile_8_16 checkPhiTile_8_17
private def checkPhiTile_9_9 : checkTree checkPhiEntry 9 4608 = true := bothTrue checkPhiTile_8_18 checkPhiTile_8_19
private def checkPhiTile_9_10 : checkTree checkPhiEntry 9 5120 = true := bothTrue checkPhiTile_8_20 checkPhiTile_8_21
private def checkPhiTile_9_11 : checkTree checkPhiEntry 9 5632 = true := bothTrue checkPhiTile_8_22 checkPhiTile_8_23
private def checkPhiTile_9_12 : checkTree checkPhiEntry 9 6144 = true := bothTrue checkPhiTile_8_24 checkPhiTile_8_25
private def checkPhiTile_9_13 : checkTree checkPhiEntry 9 6656 = true := bothTrue checkPhiTile_8_26 checkPhiTile_8_27
private def checkPhiTile_9_14 : checkTree checkPhiEntry 9 7168 = true := bothTrue checkPhiTile_8_28 checkPhiTile_8_29
private def checkPhiTile_9_15 : checkTree checkPhiEntry 9 7680 = true := bothTrue checkPhiTile_8_30 checkPhiTile_8_31
private def checkPhiTile_9_16 : checkTree checkPhiEntry 9 8192 = true := bothTrue checkPhiTile_8_32 checkPhiTile_8_33
private def checkPhiTile_9_17 : checkTree checkPhiEntry 9 8704 = true := bothTrue checkPhiTile_8_34 checkPhiTile_8_35
private def checkPhiTile_9_18 : checkTree checkPhiEntry 9 9216 = true := bothTrue checkPhiTile_8_36 checkPhiTile_8_37
private def checkPhiTile_9_19 : checkTree checkPhiEntry 9 9728 = true := bothTrue checkPhiTile_8_38 checkPhiTile_8_39
private def checkPhiTile_9_20 : checkTree checkPhiEntry 9 10240 = true := bothTrue checkPhiTile_8_40 checkPhiTile_8_41
private def checkPhiTile_9_21 : checkTree checkPhiEntry 9 10752 = true := bothTrue checkPhiTile_8_42 checkPhiTile_8_43
private def checkPhiTile_9_22 : checkTree checkPhiEntry 9 11264 = true := bothTrue checkPhiTile_8_44 checkPhiTile_8_45
private def checkPhiTile_9_23 : checkTree checkPhiEntry 9 11776 = true := bothTrue checkPhiTile_8_46 checkPhiTile_8_47
private def checkPhiTile_9_24 : checkTree checkPhiEntry 9 12288 = true := bothTrue checkPhiTile_8_48 checkPhiTile_8_49
private def checkPhiTile_9_25 : checkTree checkPhiEntry 9 12800 = true := bothTrue checkPhiTile_8_50 checkPhiTile_8_51
private def checkPhiTile_9_26 : checkTree checkPhiEntry 9 13312 = true := bothTrue checkPhiTile_8_52 checkPhiTile_8_53
private def checkPhiTile_9_27 : checkTree checkPhiEntry 9 13824 = true := bothTrue checkPhiTile_8_54 checkPhiTile_8_55
private def checkPhiTile_9_28 : checkTree checkPhiEntry 9 14336 = true := bothTrue checkPhiTile_8_56 checkPhiTile_8_57
private def checkPhiTile_9_29 : checkTree checkPhiEntry 9 14848 = true := bothTrue checkPhiTile_8_58 checkPhiTile_8_59
private def checkPhiTile_9_30 : checkTree checkPhiEntry 9 15360 = true := bothTrue checkPhiTile_8_60 checkPhiTile_8_61
private def checkPhiTile_9_31 : checkTree checkPhiEntry 9 15872 = true := bothTrue checkPhiTile_8_62 checkPhiTile_8_63
private def checkPhiTile_9_32 : checkTree checkPhiEntry 9 16384 = true := bothTrue checkPhiTile_8_64 checkPhiTile_8_65
private def checkPhiTile_9_33 : checkTree checkPhiEntry 9 16896 = true := bothTrue checkPhiTile_8_66 checkPhiTile_8_67
private def checkPhiTile_9_34 : checkTree checkPhiEntry 9 17408 = true := bothTrue checkPhiTile_8_68 checkPhiTile_8_69
private def checkPhiTile_9_35 : checkTree checkPhiEntry 9 17920 = true := bothTrue checkPhiTile_8_70 checkPhiTile_8_71
private def checkPhiTile_9_36 : checkTree checkPhiEntry 9 18432 = true := bothTrue checkPhiTile_8_72 checkPhiTile_8_73
private def checkPhiTile_9_37 : checkTree checkPhiEntry 9 18944 = true := bothTrue checkPhiTile_8_74 checkPhiTile_8_75
private def checkPhiTile_9_38 : checkTree checkPhiEntry 9 19456 = true := bothTrue checkPhiTile_8_76 checkPhiTile_8_77
private def checkPhiTile_9_39 : checkTree checkPhiEntry 9 19968 = true := bothTrue checkPhiTile_8_78 checkPhiTile_8_79
private def checkPhiTile_9_40 : checkTree checkPhiEntry 9 20480 = true := bothTrue checkPhiTile_8_80 checkPhiTile_8_81
private def checkPhiTile_9_41 : checkTree checkPhiEntry 9 20992 = true := bothTrue checkPhiTile_8_82 checkPhiTile_8_83
private def checkPhiTile_9_42 : checkTree checkPhiEntry 9 21504 = true := bothTrue checkPhiTile_8_84 checkPhiTile_8_85
private def checkPhiTile_9_43 : checkTree checkPhiEntry 9 22016 = true := bothTrue checkPhiTile_8_86 checkPhiTile_8_87
private def checkPhiTile_9_44 : checkTree checkPhiEntry 9 22528 = true := bothTrue checkPhiTile_8_88 checkPhiTile_8_89
private def checkPhiTile_9_45 : checkTree checkPhiEntry 9 23040 = true := bothTrue checkPhiTile_8_90 checkPhiTile_8_91
private def checkPhiTile_9_46 : checkTree checkPhiEntry 9 23552 = true := bothTrue checkPhiTile_8_92 checkPhiTile_8_93
private def checkPhiTile_9_47 : checkTree checkPhiEntry 9 24064 = true := bothTrue checkPhiTile_8_94 checkPhiTile_8_95
private def checkPhiTile_9_48 : checkTree checkPhiEntry 9 24576 = true := bothTrue checkPhiTile_8_96 checkPhiTile_8_97
private def checkPhiTile_9_49 : checkTree checkPhiEntry 9 25088 = true := bothTrue checkPhiTile_8_98 checkPhiTile_8_99
private def checkPhiTile_9_50 : checkTree checkPhiEntry 9 25600 = true := bothTrue checkPhiTile_8_100 checkPhiTile_8_101
private def checkPhiTile_9_51 : checkTree checkPhiEntry 9 26112 = true := bothTrue checkPhiTile_8_102 checkPhiTile_8_103
private def checkPhiTile_9_52 : checkTree checkPhiEntry 9 26624 = true := bothTrue checkPhiTile_8_104 checkPhiTile_8_105
private def checkPhiTile_9_53 : checkTree checkPhiEntry 9 27136 = true := bothTrue checkPhiTile_8_106 checkPhiTile_8_107
private def checkPhiTile_9_54 : checkTree checkPhiEntry 9 27648 = true := bothTrue checkPhiTile_8_108 checkPhiTile_8_109
private def checkPhiTile_9_55 : checkTree checkPhiEntry 9 28160 = true := bothTrue checkPhiTile_8_110 checkPhiTile_8_111
private def checkPhiTile_9_56 : checkTree checkPhiEntry 9 28672 = true := bothTrue checkPhiTile_8_112 checkPhiTile_8_113
private def checkPhiTile_9_57 : checkTree checkPhiEntry 9 29184 = true := bothTrue checkPhiTile_8_114 checkPhiTile_8_115
private def checkPhiTile_9_58 : checkTree checkPhiEntry 9 29696 = true := bothTrue checkPhiTile_8_116 checkPhiTile_8_117
private def checkPhiTile_9_59 : checkTree checkPhiEntry 9 30208 = true := bothTrue checkPhiTile_8_118 checkPhiTile_8_119
private def checkPhiTile_9_60 : checkTree checkPhiEntry 9 30720 = true := bothTrue checkPhiTile_8_120 checkPhiTile_8_121
private def checkPhiTile_9_61 : checkTree checkPhiEntry 9 31232 = true := bothTrue checkPhiTile_8_122 checkPhiTile_8_123
private def checkPhiTile_9_62 : checkTree checkPhiEntry 9 31744 = true := bothTrue checkPhiTile_8_124 checkPhiTile_8_125
private def checkPhiTile_9_63 : checkTree checkPhiEntry 9 32256 = true := bothTrue checkPhiTile_8_126 checkPhiTile_8_127
private def checkPhiTile_10_0 : checkTree checkPhiEntry 10 0 = true := bothTrue checkPhiTile_9_0 checkPhiTile_9_1
private def checkPhiTile_10_1 : checkTree checkPhiEntry 10 1024 = true := bothTrue checkPhiTile_9_2 checkPhiTile_9_3
private def checkPhiTile_10_2 : checkTree checkPhiEntry 10 2048 = true := bothTrue checkPhiTile_9_4 checkPhiTile_9_5
private def checkPhiTile_10_3 : checkTree checkPhiEntry 10 3072 = true := bothTrue checkPhiTile_9_6 checkPhiTile_9_7
private def checkPhiTile_10_4 : checkTree checkPhiEntry 10 4096 = true := bothTrue checkPhiTile_9_8 checkPhiTile_9_9
private def checkPhiTile_10_5 : checkTree checkPhiEntry 10 5120 = true := bothTrue checkPhiTile_9_10 checkPhiTile_9_11
private def checkPhiTile_10_6 : checkTree checkPhiEntry 10 6144 = true := bothTrue checkPhiTile_9_12 checkPhiTile_9_13
private def checkPhiTile_10_7 : checkTree checkPhiEntry 10 7168 = true := bothTrue checkPhiTile_9_14 checkPhiTile_9_15
private def checkPhiTile_10_8 : checkTree checkPhiEntry 10 8192 = true := bothTrue checkPhiTile_9_16 checkPhiTile_9_17
private def checkPhiTile_10_9 : checkTree checkPhiEntry 10 9216 = true := bothTrue checkPhiTile_9_18 checkPhiTile_9_19
private def checkPhiTile_10_10 : checkTree checkPhiEntry 10 10240 = true := bothTrue checkPhiTile_9_20 checkPhiTile_9_21
private def checkPhiTile_10_11 : checkTree checkPhiEntry 10 11264 = true := bothTrue checkPhiTile_9_22 checkPhiTile_9_23
private def checkPhiTile_10_12 : checkTree checkPhiEntry 10 12288 = true := bothTrue checkPhiTile_9_24 checkPhiTile_9_25
private def checkPhiTile_10_13 : checkTree checkPhiEntry 10 13312 = true := bothTrue checkPhiTile_9_26 checkPhiTile_9_27
private def checkPhiTile_10_14 : checkTree checkPhiEntry 10 14336 = true := bothTrue checkPhiTile_9_28 checkPhiTile_9_29
private def checkPhiTile_10_15 : checkTree checkPhiEntry 10 15360 = true := bothTrue checkPhiTile_9_30 checkPhiTile_9_31
private def checkPhiTile_10_16 : checkTree checkPhiEntry 10 16384 = true := bothTrue checkPhiTile_9_32 checkPhiTile_9_33
private def checkPhiTile_10_17 : checkTree checkPhiEntry 10 17408 = true := bothTrue checkPhiTile_9_34 checkPhiTile_9_35
private def checkPhiTile_10_18 : checkTree checkPhiEntry 10 18432 = true := bothTrue checkPhiTile_9_36 checkPhiTile_9_37
private def checkPhiTile_10_19 : checkTree checkPhiEntry 10 19456 = true := bothTrue checkPhiTile_9_38 checkPhiTile_9_39
private def checkPhiTile_10_20 : checkTree checkPhiEntry 10 20480 = true := bothTrue checkPhiTile_9_40 checkPhiTile_9_41
private def checkPhiTile_10_21 : checkTree checkPhiEntry 10 21504 = true := bothTrue checkPhiTile_9_42 checkPhiTile_9_43
private def checkPhiTile_10_22 : checkTree checkPhiEntry 10 22528 = true := bothTrue checkPhiTile_9_44 checkPhiTile_9_45
private def checkPhiTile_10_23 : checkTree checkPhiEntry 10 23552 = true := bothTrue checkPhiTile_9_46 checkPhiTile_9_47
private def checkPhiTile_10_24 : checkTree checkPhiEntry 10 24576 = true := bothTrue checkPhiTile_9_48 checkPhiTile_9_49
private def checkPhiTile_10_25 : checkTree checkPhiEntry 10 25600 = true := bothTrue checkPhiTile_9_50 checkPhiTile_9_51
private def checkPhiTile_10_26 : checkTree checkPhiEntry 10 26624 = true := bothTrue checkPhiTile_9_52 checkPhiTile_9_53
private def checkPhiTile_10_27 : checkTree checkPhiEntry 10 27648 = true := bothTrue checkPhiTile_9_54 checkPhiTile_9_55
private def checkPhiTile_10_28 : checkTree checkPhiEntry 10 28672 = true := bothTrue checkPhiTile_9_56 checkPhiTile_9_57
private def checkPhiTile_10_29 : checkTree checkPhiEntry 10 29696 = true := bothTrue checkPhiTile_9_58 checkPhiTile_9_59
private def checkPhiTile_10_30 : checkTree checkPhiEntry 10 30720 = true := bothTrue checkPhiTile_9_60 checkPhiTile_9_61
private def checkPhiTile_10_31 : checkTree checkPhiEntry 10 31744 = true := bothTrue checkPhiTile_9_62 checkPhiTile_9_63
private def checkPhiTile_11_0 : checkTree checkPhiEntry 11 0 = true := bothTrue checkPhiTile_10_0 checkPhiTile_10_1
private def checkPhiTile_11_1 : checkTree checkPhiEntry 11 2048 = true := bothTrue checkPhiTile_10_2 checkPhiTile_10_3
private def checkPhiTile_11_2 : checkTree checkPhiEntry 11 4096 = true := bothTrue checkPhiTile_10_4 checkPhiTile_10_5
private def checkPhiTile_11_3 : checkTree checkPhiEntry 11 6144 = true := bothTrue checkPhiTile_10_6 checkPhiTile_10_7
private def checkPhiTile_11_4 : checkTree checkPhiEntry 11 8192 = true := bothTrue checkPhiTile_10_8 checkPhiTile_10_9
private def checkPhiTile_11_5 : checkTree checkPhiEntry 11 10240 = true := bothTrue checkPhiTile_10_10 checkPhiTile_10_11
private def checkPhiTile_11_6 : checkTree checkPhiEntry 11 12288 = true := bothTrue checkPhiTile_10_12 checkPhiTile_10_13
private def checkPhiTile_11_7 : checkTree checkPhiEntry 11 14336 = true := bothTrue checkPhiTile_10_14 checkPhiTile_10_15
private def checkPhiTile_11_8 : checkTree checkPhiEntry 11 16384 = true := bothTrue checkPhiTile_10_16 checkPhiTile_10_17
private def checkPhiTile_11_9 : checkTree checkPhiEntry 11 18432 = true := bothTrue checkPhiTile_10_18 checkPhiTile_10_19
private def checkPhiTile_11_10 : checkTree checkPhiEntry 11 20480 = true := bothTrue checkPhiTile_10_20 checkPhiTile_10_21
private def checkPhiTile_11_11 : checkTree checkPhiEntry 11 22528 = true := bothTrue checkPhiTile_10_22 checkPhiTile_10_23
private def checkPhiTile_11_12 : checkTree checkPhiEntry 11 24576 = true := bothTrue checkPhiTile_10_24 checkPhiTile_10_25
private def checkPhiTile_11_13 : checkTree checkPhiEntry 11 26624 = true := bothTrue checkPhiTile_10_26 checkPhiTile_10_27
private def checkPhiTile_11_14 : checkTree checkPhiEntry 11 28672 = true := bothTrue checkPhiTile_10_28 checkPhiTile_10_29
private def checkPhiTile_11_15 : checkTree checkPhiEntry 11 30720 = true := bothTrue checkPhiTile_10_30 checkPhiTile_10_31
private def checkPhiTile_12_0 : checkTree checkPhiEntry 12 0 = true := bothTrue checkPhiTile_11_0 checkPhiTile_11_1
private def checkPhiTile_12_1 : checkTree checkPhiEntry 12 4096 = true := bothTrue checkPhiTile_11_2 checkPhiTile_11_3
private def checkPhiTile_12_2 : checkTree checkPhiEntry 12 8192 = true := bothTrue checkPhiTile_11_4 checkPhiTile_11_5
private def checkPhiTile_12_3 : checkTree checkPhiEntry 12 12288 = true := bothTrue checkPhiTile_11_6 checkPhiTile_11_7
private def checkPhiTile_12_4 : checkTree checkPhiEntry 12 16384 = true := bothTrue checkPhiTile_11_8 checkPhiTile_11_9
private def checkPhiTile_12_5 : checkTree checkPhiEntry 12 20480 = true := bothTrue checkPhiTile_11_10 checkPhiTile_11_11
private def checkPhiTile_12_6 : checkTree checkPhiEntry 12 24576 = true := bothTrue checkPhiTile_11_12 checkPhiTile_11_13
private def checkPhiTile_12_7 : checkTree checkPhiEntry 12 28672 = true := bothTrue checkPhiTile_11_14 checkPhiTile_11_15
private def checkPhiTile_13_0 : checkTree checkPhiEntry 13 0 = true := bothTrue checkPhiTile_12_0 checkPhiTile_12_1
private def checkPhiTile_13_1 : checkTree checkPhiEntry 13 8192 = true := bothTrue checkPhiTile_12_2 checkPhiTile_12_3
private def checkPhiTile_13_2 : checkTree checkPhiEntry 13 16384 = true := bothTrue checkPhiTile_12_4 checkPhiTile_12_5
private def checkPhiTile_13_3 : checkTree checkPhiEntry 13 24576 = true := bothTrue checkPhiTile_12_6 checkPhiTile_12_7
private def checkPhiTile_14_0 : checkTree checkPhiEntry 14 0 = true := bothTrue checkPhiTile_13_0 checkPhiTile_13_1
private def checkPhiTile_14_1 : checkTree checkPhiEntry 14 16384 = true := bothTrue checkPhiTile_13_2 checkPhiTile_13_3
private def checkPhi_all : checkTree checkPhiEntry 15 0 = true := bothTrue checkPhiTile_14_0 checkPhiTile_14_1

private lemma phiTab_eq (x : ℕ) (hx1 : 1 ≤ x) (hxhi : x ≤ 18750) : Nat.totient x = phiTab x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hchk := checkTree_sound checkPhiEntry 15 0 checkPhi_all x (Nat.zero_le x) (by omega)
    unfold checkPhiEntry at hchk
    have hne0 : (x == 0 || 18750 < x) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      omega
    rw [hne0, if_neg Bool.false_ne_true] at hchk
    by_cases hx1_eq : x = 1
    · subst hx1_eq
      simp only [beq_self_eq_true, ite_true, beq_iff_eq] at hchk
      rw [Nat.totient_one, hchk]
    · have hne1 : (x == 1) = false := beq_false_of_ne hx1_eq
      rw [hne1, if_neg Bool.false_ne_true] at hchk
      dsimp only at hchk
      set p := lpfTab x
      by_cases hp0 : p = 0
      · rw [hp0] at hchk
        simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hx2, hnodiv⟩, hphi⟩ := hchk
        have hxpr : x.Prime := by
          by_contra hnotp
          have hmf : x.minFac.Prime := Nat.minFac_prime (by omega)
          have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnotp
          have hmf_le : x.minFac ≤ 136 := by nlinarith
          have hmf_lt : x.minFac < x := by
            have := hmf.two_le; nlinarith
          have hmf_mem : x.minFac ∈ SMALL_PRIMES := prime_le_136_mem x.minFac hmf hmf_le
          have hmf_mod : x % x.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x)
          have hany : (SMALL_PRIMES.any fun d => d < x && x % d == 0) = true := by
            rw [List.any_eq_true]
            exact ⟨x.minFac, hmf_mem, by simp [hmf_lt, hmf_mod]⟩
          rw [hany] at hnodiv
          exact absurd hnodiv (by decide)
        rw [Nat.totient_prime hxpr, hphi]
      · have hpne0 : (p == 0) = false := beq_false_of_ne hp0
        rw [hpne0, if_neg Bool.false_ne_true] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨⟨hp_mem, hpx⟩, hpmod⟩, hphi⟩ := hchk
        have hp_pr : p.Prime := small_primes_prime p hp_mem
        have hpdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hpmod
        set q := x / p
        have hxq : x = p * q := (Nat.mul_div_cancel' hpdvd).symm
        have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp_pr.pos
        have hq_lt : q < x := by
          have := hp_pr.two_le
          nlinarith
        have ihq : Nat.totient q = phiTab q := ih q hq_lt hq_pos (by omega)
        by_cases hqp : q % p = 0
        · simp only [hqp, ite_true] at hphi
          have hpdvdq : p ∣ q := Nat.dvd_of_mod_eq_zero hqp
          rw [hphi, hxq, Nat.totient_mul_of_prime_of_dvd hp_pr hpdvdq, ihq]
        · simp only [hqp, ite_false] at hphi
          have hndvdq : ¬ p ∣ q := fun h => hqp (Nat.mod_eq_zero_of_dvd h)
          have hcop : Nat.Coprime p q := hp_pr.coprime_iff_not_dvd.mpr hndvdq
          rw [hphi, hxq, Nat.totient_mul hcop, Nat.totient_prime hp_pr, ihq]

private def witnessChunks : Array ℕ := #[
  31179620475739244406831798655259133916567687553351797877368443213460033977524705886157051619705303372925974704524608099182576515359023709905457517098537907756080703961149978775505614727344139679641300051849140266932423428535573701626431943727211654387909446348451885771286234550237357807300699877313134289146633244598964048383897567715925017441450071424535902363508459649098840891266033705748986771913789225943276228170329367499502832097250218566280855360362315079547993341451440437137913438152516366276897056657084153118988112819259867717387922294175891186838804304680787031900014569877032835669662721050207344510807181524873252456994804986971945607675816004680981638337136623103376315238631580506131233383892422875762174502740815087615222056457805125270278349118189219025968961965446106458264054897291870041302066138264699373391474247587838387515509031958943725214269101945672346800565335580558394064258868166993430188090133908445787232991142796035824609001587764440883783381790536067037804622221153722430772432070745240037806384161863332937946199850502252266335735990407729983569680364573213148579162863343889346397183429274320717241491255916474363420745967773843925108794224536777001911335049489254686791396495996856049592551354334964164347441265377333498102144660052265281504458505590261655612402244288631,
  30349478050673026354455179568538132561650789634119742384457232942149217566425932998778401445106226497123639248151114553574285972645567431630717620664917384518901496215878746833449905730125410668812853033910587734455775537186769506778384223229485003136245117217311090136111003079797837343899479019106035693891802995773683712384283925303923534212030778787005194596091335541474981252943382884338589289712232299545708649763931618012987911318007944903523655640445932450735481757985339947571977991833667211498231834084989127216844043990739656570791045325895548562209171726179487807661536241769403202242389107792735785646634470763854100486511314948210361065033938047487991650145656770729196160513464350694718638068750504193072951723381651615223658545780918299366326769016433584859792812699691090208834766580795180056870089076613720529858463188220912113780337702272216145057323402723506005425249591199685361268635688064078943991397163365821699911629756773989191566119656274570811974167524142285353153350744660670647877313678230518183823645659819428447255634311209205268981162666569591147884431129091797576784108608090374869635476067239171388174106709482513734769873503474233273028350547406620961383242826415236308740677847287480858278220065107776330650262687817280097495330633781764006342943208858387066723497668509983,
  30619130547998072661806001125866881534944480005411310671076659819507081990007742197052854558495757599832828231983514474386452647829057306317948926473005766502212864766282497606639698024469622940223916524924262898122347360568855167859002122509115958464246046687778806847377248325443863740021599939311560126980623425715221523735975932129391418295725878108426606294122261788087343432635499733241255203739306889609121430629585246204261478627101804050193868295792871782559364431909098603549330735759088942910022211094534403837437002011228417955567217120213546156915021709405699832940673234568334465151103856070705755709613910812219125733669944558703092595717124225258037092450829132425937614551254528669023801519281318424600469646275248501195341789871232557050179318884845560517910415675605661624307935919672062803068604177396229563781236336780130794983223770124661228043372104335772802355849823378976857598091912247786076120433017839018653863977818529131402943549447963777911120890096034622954628974986405513085048392580274337140430657619864989403198548958379738275773343477375137164395569449699017701553849003569548943214497418686021513391208297243645404687576727742614660800606543560909640463468882782540104003301048067789439476453583432182686906677827875618700701587277331190912682991571408240533059414493825084,
  31283192686895174739232508538774736740030475440580243705911182895548367139175033340659705380634934996459435563244702940097145253656616878278317610990705143458519930694258020895556048383637938982263361290869937873365168698713027546569711955237090291436325445454702558844193326560715118256788586958134508124394412430852415559007011005899862599574864317110841063481650860820624460521736785216034845500685741196627695712266015618211660704059036318584390846363064847490795999464153116938052400527088166682096785986927883385904178183741685640853662876498683058324485783610459775570476525974715106186260305959285193057795683568530220784793839172050265051079398253521274667912597566795285944682820681707262816963040188842619640033055148429846868890592330826590148615476412430098428166079152445410803262845121388350945265196798078995663839659874248647650855527677321096305432935630010845595266280577252643764817148051611155684940669004565852455385772046694519246749371778855030462493164613016195130957511299615882411345168214814103846581837741177353548567840192856389459570217867826469412248732020656954993957553547332881121870686448606552573948769559249023109980249630766042084661138263507847416930362487284640418101702400217283434492175423234731334395788991969415942008796295436177738497709744978401256530878773887765,
  62973834012030979983485620931317441354071879981271921790522335694109747030848858486447931910494712546243033307026842617635063579548439827078755655671558264808597312835570114350605677910426704986645208547715882736953913231876515396643362914395092780834088173971076759706091792103514997516253231265482264901743699489953745755217474007418317261736567291532056092821957656275169562169348363374226645353700702283879420613787315977157732240740464511199349927971608645477548257508404426193941630526007371353928959536545569872958334548403517174191553455599029971568997424965970496311895399872251090556143370095801592357496669303130947033248940231950335452018327863021221736600938652423739396585745989729984618319396325200153668263089618692113609196592477447108961039216111405404485726596465450160820263875344667142254587634483449702984739807270440912849125106706252045622287806863865059167506107311436483477392723110409044204041174109980065048150700842588567637110410012766945860605262683186530765116202220983821178384195738163682069812698280972091965526116889149776937630129154386717509427317738585276042052974889861907230854696463926929582414248799838564462493707643877140314957914306469633110116304962320893158292427039767531954427155762531776068815664469690255144962572652196802614098237249621930392557670925037,
  28149210589081238798759669741492108245842937623651674097211339955414216840693549430771900607057933561628909391088574425409365823222865958642629553169793662924785078781557629816037842047134663419856051843393562072024307971590783678027071743876341323409960198781836115091337143142016258649940725316726152007941139775694880581725019996426467676591619953529355246917543881703631518105697596682001024893758891439868259760975048217906353503912660244571041139875343655187670022145699306859656745482844573199306265286491347899693561249866982802861116937688162553812014433964266083913069534541288726269437303264064987176848628065700456873889660200710730669697962935651617251701176384739406155522146602056096210653508470601798102392021818809568467020550179011952904247468390153919772033511120761137247298571230901301909815645973858782267188163505791332162515453346606224471127260605617034041926770552289128464357164587007105494246061788356066892523907896259526926999138298462701312273167066542699226458029377086269513758980937180218382610161536148969630117402784406417372146199567516120568324229800010677373554228100047772895251547271887313184240539663859514522434021508044163958455226219109680048046874918271574909962117684395338265359956913785666980022049312270403338551163871890546664648097496771397145272029315133,
  60482163705094767010032670947175961954882013293048087496923910560515296392978018240262297641691980543565876308746911399520401595117360226709263079681924074339668235626215452198701639305598513914282481937939578754313783850190003551920081451470068065469336668464942108067842330851670844353287025467182994110596716580742349444022211112902297329969103250447035413547941569468714954689887784009318879505560391733270782616097172355329376668421502285749051874872967979652052682239865460066268691376748242895406932052257264160631327606338205071386159755912078172687946403666227960350315818664985531635013743076613646809547602674810786029560421328396738432771789564412327135426558219338237596838226145626086031386000280710313623881897026710175184390051922914497585325185892937979626284279547796354909982880387555602679801240373326685479740479709467530742270179760152446417805336061853236798106663821329620772802959833143198249842287038737512873432204858221770032640943863722036246029066832789248402875216942078153787998832468374920537358182581585957850131078788797081387080913792017368248184860608478641517863576532995959576398134356811158627191451081596153952778716517384372915054900617959227527465859890974706044948418735925100665952595293738744402188504710720002341390220090067910685878971862211188689072222192566485,
  31740815557440897552037823672619301110130495712914628950888168377212838561652289875776437837521734939272482587266088688937718174519089966179438905185858076050624143918532500050314374731996380656296845335044398671268162529128984385635593853822815041049091136389261182516204196154459990186331062255009077810747854252280356606425714193992896522057269273303839743624329582366568330019388643495756767342004174868566968632160881692844168890263148069742235831055223287084089528174519486635153517453667492846512496593480670621101326178738918535887735622044135472915270965059784076508289537268948841883418321565090167643375766947383530644481271552298143017386145299953998457709568148398238320867823307138676590329765296031947110875547975142755687021584437738438002276127255189479291895752479865951608766425798652953419761225054598464950271028568006720571797049537048432481817882917107146803724401743464010893728347140879094288355242553883640217751495038688233200089647772425720955342942727851947787701589809172294864549075221381089662374342844182096406689929651080281973232011225578164932380789895279956684559358732709630319342914269849256223182103215173643649745510034744423171777066561001189085291313752454427937569671140167647388785175200422169467141065632240229756919351938834908890340972904936100374520543632196339,
  60576011605932241560500502837287954976535830505799218741572511041091642324029635390968250114860133619821028011448116951717313401399589609116325481411019405242560866735904836825568573651027680151263147567726033607184128599052736711338787087040371802563446448413704023631963452610553296643316490058123334309149009374100162184199628523360739860943854343128537546359555720256779839482907019379961661628379243846050798022992853797349460548814109573503216453497010103385858354035888659669562498011395651247223531360203369274503682491177601553103431106651188499491923378397327377223287248915410466162650598986291539968002037139908109603448806031231603901030996369589653984634734462803411251157591052083045374505497618807673752338984805416473758446443473187956205275926403086334125646113143197230604287140324473468321382169693710427956465244455155765867269503026106021273313178196452507381528662992023095595461939025895276326315175602988681934336201937008447490518802010010997065094360920079782978720306446329010594662574544276743938252889521873410559504457130509282760964524654997899011365349608308819817020794018635382046153897436693200831051654731775925468465841499271884065447572528252122872920038524232548559383240756888539757968816310349652428389769567427549920811779546182603198120106556025884628752518705087061,
  61135136368221849607103781600209044506066092992314549977241090746934023321872586596052258175322347387446231509236915366360757723735784797911341840719224801357314656465341518315810403747044426260306368136191236951925297061808434147891720729450890179300941669455639689576879077269868083348272253530105962501086660227256608118631562308683945286961814018252066527773588000234313846776408308900203775270584311349785260980566988536583304927646016571732448733622098621459398560353369701681050240572822259731086061944970663126901576673637688981968897199076877917593595356704158993456123599205731873387446027808471443083569551534799741937372715107045704623293262528980297664081827817294108221469161589609190281231845192843866416524274712115415361057420495120111247947934517662474382100544524527054888926778134408568118341782517348227049246159067465048402388977972922321105777951943781184377602553886678830665894686688585564520315395101745008853699158459064685938975354986837152290945382920815399380505929554391142930587190540070577862291366119594317095053962937509904440556738037483936090588116342711276637741541477607852543182422716126434559047183651127298708679692749314205085393895801434768436558404139996094374509440608923038588104031807117819933243549350360402530953829982834487101677359911763763661548508544139613,
  61971271669244783684583412343904078739903557219185032948032803931247889839592639328691812807026207255166219687041358135293258912285231552663272660473731456502407126217506430287956136430106997091575813111884192210104061928739353606444665711373496308286601884189881517734510842008728859210582018783394063440667693090632190185707247297341433628739487118348247819448760595011758899048207689742215119543136661387498459994182272104730093438861359923852731746051524414603093846755746530824213620068702035756284954606837066076434618765266020245207694554587462070148438004755400274074093880244520847687114913686099856525801492978810573822095706322569345281980287239129837308823462461189549212838170194012075767493007563350834824625523540874066517152619588142129871245924542682901858106850922174632027273729169693063226866043887642013568567560999336352413008430111539878262463024556960049387527443285847620751905242218772540372999521404467182833384708395279683663760715855609205506676620589835074939761330571808707769771193201808325825129267122398397926332313708786396281919329459597443686238996789490388536708868084010906219794495221005641941360950901877558416779220318165947791925581600764048513358492741812946347698923640295053636565652156748665510920247493835054190486611492702247660798845412152968434276643728326752,
  841928391293807651117043459675401133793948417963401083704915361604750991267397806090482166479280588788841670335668928931030238942047428319693289818716497597642344897601200169308240223673352104845825047406534092995636803666793754832212200833666533100651208737250593586073851869716060002404322417937678339581374561164931692087541331486098235090327278896021734292108904205450865805507755757948020794940357195598754150640534138516518494894783773713908914075759885737557971429174162296085374568065848382357318923578723060909628951812554134470027961311019763055513152336274381631250488505930837747268551255648359815362068831259796520520856374029929035951495670362186181598935922723714748490905594448295475843015937453686563063699871032768440560749785292353505899876866270180682836888827739273835744275461014516492752452088976127003948697770486813953639982761309868093390903624238682540010202449295579911339159453736588054520329229353951257412308342113676354729051822182369434566746157854549228655779790133437714901964038486678447487769256969530921396040638807845519421443376772750618052050947924606213559335092325710946609505578523576842589856121139857752371754227292347716039325576418943368561500718274766148049669773569059763335235466701519475131497754862599201988919203861928358618058690344797774605790652335670,
  95854219234447901056584988385878094560919788165298752361731458751217696684965143710141535812156899027560078291510506845451297166196316841844128192455790557247148191359696655628052721014692816795285747529768203149452929063585329100074702719789558910127175560955748324496441510855029669656195781870418818634778574394567617734836762164460264848381989429938692652253492256667900812150196104698066502684700831118897970357609442455720186745235287309072235550062733700174412292170558949910300774756951593958818425511727437186898853737256559113008050643174500717732886420939172553123311668812217636598730003442687135788887838247449056312249284756281695831583293766668582565075124387516375738860197269022308759322416621607818870031262409611514750532531344280669138741769939188643527027565562120913290873597344185610342548938233792716239391070045959473706623894388466441852915648624149657116335459640290022815426445249743752869579297770525833532358725882096126582147632167460486961692665645403949701110912026880134536163544543143638006335607724377917921024688566943662548638570842512517770666093271939167543338493620971807035503894456888617157173411468958139107187374392547004731391414291946640684294747479325976278651866496210282237571839412766482218104056729274306202257554001251359107702535675311998539545663587420337,
  64023908494545982411885111577488773113250193409937258754003989126048601032790618330038639420274325644768995405648871998759915605014730720769464645685859095726171397355474212681507655271424250956302443856152634225807737435307118412273187128082457582615391691472686878173882157966224274862280307854247627443407767812769589938935109441201226276035756917217824243686105374257730647127630727735966532289035921447917861816555014123998044029585445393575102163350802654081660293364550097361583903267707015858535284363549990035774538123104696124492357802731097029315091904078528079877831616678473105813914109705478681159692202868614696987040693225057349363016553478437901413834453410525054542650850896216142048006860439203521964556835719078790901738029077103525236441315299619653266434691831656410468939520334420708985118044163789262043799689926133979993845873357251566745090458322827890652831539567822840152644012823245549544388878920215026085376876724126801355784816370231840708025921272422272807967154554949377856606717930207005035845454524539646312149520214373984422283147848869646191780262662396791378563525553831125832397171144861135714508698080044938232553977823064777095349566245670712168730008260044578772572449774925469012555597289348670917584982188618638766226410463620529276879823107926791779453914629080560,
  10301937743874820099311491174396772655104094653453128705160762407802480272192913525251772084129444565704575723071609441657470547385194629200235138971454503391743516724689391171179114827174236979338484897557968316556099302931794572047262684596362111878535848896462294633497325965524738603763125884486123642258570656901895841960556602716948808617003964546364192469024448565340764309382670723558789157515520691242525375124222771713304305696877545345500487178493323351232444761537384755167216669452274327832918396826492241123745602695482053803802864433626417550725865768382625834986024049195361887332168417589188540919423494135716574857320279225071911720903841359784115739733388450578261710266011445492202422561330988635167655688447607192870636039611168258864933120450366490787216571847003578399885993216418587394949981339637589088734730176919751165111]

private def witK (x : ℕ) : ℕ :=
  (witnessChunks[x/256]?.getD 0 >>> (17 * (x%256) + 0)) &&& 32767
private def witEIdx (x : ℕ) : ℕ :=
  (witnessChunks[x/256]?.getD 0 >>> (17 * (x%256) + 15)) &&& 3
private def checkWit (i : ℕ) : Bool :=
  if 3750 ≤ i then true
  else
    let n := i + 15001
    let k := witK i
    let ei := witEIdx i
    0 < k && k < n && ei < 4 && 3 * phiTab k + phiTab (n - k) == 6 * eVal ei

private def checkWitTile_8_0 : checkTree checkWit 8 0 = true := by decide +kernel
private def checkWitTile_8_1 : checkTree checkWit 8 256 = true := by decide +kernel
private def checkWitTile_8_2 : checkTree checkWit 8 512 = true := by decide +kernel
private def checkWitTile_8_3 : checkTree checkWit 8 768 = true := by decide +kernel
private def checkWitTile_8_4 : checkTree checkWit 8 1024 = true := by decide +kernel
private def checkWitTile_8_5 : checkTree checkWit 8 1280 = true := by decide +kernel
private def checkWitTile_8_6 : checkTree checkWit 8 1536 = true := by decide +kernel
private def checkWitTile_8_7 : checkTree checkWit 8 1792 = true := by decide +kernel
private def checkWitTile_8_8 : checkTree checkWit 8 2048 = true := by decide +kernel
private def checkWitTile_8_9 : checkTree checkWit 8 2304 = true := by decide +kernel
private def checkWitTile_8_10 : checkTree checkWit 8 2560 = true := by decide +kernel
private def checkWitTile_8_11 : checkTree checkWit 8 2816 = true := by decide +kernel
private def checkWitTile_8_12 : checkTree checkWit 8 3072 = true := by decide +kernel
private def checkWitTile_8_13 : checkTree checkWit 8 3328 = true := by decide +kernel
private def checkWitTile_8_14 : checkTree checkWit 8 3584 = true := by decide +kernel
private def checkWitTile_8_15 : checkTree checkWit 8 3840 = true := by decide +kernel
private def checkWitTile_9_0 : checkTree checkWit 9 0 = true := bothTrue checkWitTile_8_0 checkWitTile_8_1
private def checkWitTile_9_1 : checkTree checkWit 9 512 = true := bothTrue checkWitTile_8_2 checkWitTile_8_3
private def checkWitTile_9_2 : checkTree checkWit 9 1024 = true := bothTrue checkWitTile_8_4 checkWitTile_8_5
private def checkWitTile_9_3 : checkTree checkWit 9 1536 = true := bothTrue checkWitTile_8_6 checkWitTile_8_7
private def checkWitTile_9_4 : checkTree checkWit 9 2048 = true := bothTrue checkWitTile_8_8 checkWitTile_8_9
private def checkWitTile_9_5 : checkTree checkWit 9 2560 = true := bothTrue checkWitTile_8_10 checkWitTile_8_11
private def checkWitTile_9_6 : checkTree checkWit 9 3072 = true := bothTrue checkWitTile_8_12 checkWitTile_8_13
private def checkWitTile_9_7 : checkTree checkWit 9 3584 = true := bothTrue checkWitTile_8_14 checkWitTile_8_15
private def checkWitTile_10_0 : checkTree checkWit 10 0 = true := bothTrue checkWitTile_9_0 checkWitTile_9_1
private def checkWitTile_10_1 : checkTree checkWit 10 1024 = true := bothTrue checkWitTile_9_2 checkWitTile_9_3
private def checkWitTile_10_2 : checkTree checkWit 10 2048 = true := bothTrue checkWitTile_9_4 checkWitTile_9_5
private def checkWitTile_10_3 : checkTree checkWit 10 3072 = true := bothTrue checkWitTile_9_6 checkWitTile_9_7
private def checkWitTile_11_0 : checkTree checkWit 11 0 = true := bothTrue checkWitTile_10_0 checkWitTile_10_1
private def checkWitTile_11_1 : checkTree checkWit 11 2048 = true := bothTrue checkWitTile_10_2 checkWitTile_10_3
private def checkWit_all : checkTree checkWit 12 0 = true := bothTrue checkWitTile_11_0 checkWitTile_11_1

set_option maxRecDepth 50000 in
private lemma prime_eVal (i : ℕ) (hi : i < 4) : (2 ^ eVal i + 3).Prime := by
  interval_cases i
  · have h : 2 ^ eVal 0 + 3 = 101745825697019260773923519755878567461315282017759829107608914364075275235254395622580447400994175578963163918967182013639660669771108475957692810857098847138903161308502419410142185759152435680068435915159402496058513611411689167650819 := by decide +kernel
    rw [h]; exact certPrime119
  · have h : 2 ^ eVal 1 + 3 = 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 := by decide +kernel
    rw [h]; exact certPrime120
  · have h : 2 ^ eVal 2 + 3 = 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 := by decide +kernel
    rw [h]; exact certPrime121
  · have h : 2 ^ eVal 3 + 3 = 15197858467773076069595884629476122537452672972684140846602291032962295983038456424384302400503621296096973044251197466481063361253266246163740813613568975094617882518559199500892450889432565866655612917556659467320078967013945115405256142320934837589401401182197204675631423724409521806438977041159494969276230243513153804610874876819292853769723725467815871078390434507208687500911363165763239020331731234326220750318581673701330098761359286038197700328603809486216173057061315829463038979899035942628245550003828486215380442666556290726834967671801230626025331626389643141741194970387912250369301119273473081077446208014054654789298828624015551884398196624100058371584064574820193326380038125788583950188626264209230197810497471589187375364612665893972651554312777212043646037408031283919259774183207402777992294709276683075407243481065428869446373994992472813572573732743619228867052041127387438920859582808085777461044320703606946778715063874577484468514350357149192904178923286906367858598267406702765124644319521892614696539683400179392855364240942025885622517282854604313899767548093258533141006932043068592297086867686055220217370917789276079360613967618169658667854283943474163702964444844663862547753434114686979 := by decide +kernel
    rw [h]; exact extra78

end TotientPowers

open TotientPowers in
theorem OMA.solution : OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro n hlo hhi
  set i := n - 15001
  have hi_lt : i < 3750 := by omega
  have hchk := checkTree_sound checkWit 12 0 checkWit_all i (Nat.zero_le i) (by omega)
  unfold checkWit at hchk
  have hnotge : ¬ (3750 ≤ i) := by omega
  rw [if_neg (by simpa using hnotge)] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hk_pos, hk_lt⟩, hei⟩, heq⟩ := hchk
  have hn_eq : i + 15001 = n := by omega
  rw [hn_eq] at hk_lt heq
  set k := witK i
  set m := n - k
  set ei := witEIdx i
  refine ⟨k, m, eVal ei, hk_pos, by omega, by omega, ?_, prime_eVal ei hei⟩
  rw [phiTab_eq k hk_pos (by omega), phiTab_eq m (by omega) (by omega)]
  exact heq
