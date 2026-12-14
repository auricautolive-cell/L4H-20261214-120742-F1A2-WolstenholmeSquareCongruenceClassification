import Mathlib

open scoped BigOperators
open Finset

private def B (n : ℕ) : ℕ := Nat.choose (2*n-1) (n-1)

private theorem cast_prod_pair (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (odd : Odd n) (closed : ∀ i ∈ Ico 1 n, P i → P (n-i)) (f : ℕ → ℕ) :
    ∏ i ∈ (Ico 1 n).filter P, f i =
      ∏ i ∈ ((Ico 1 n).filter P).filter (fun i => 2*i<n), (f i * f (n-i)) := by
  let s := (Ico 1 n).filter P
  have flip (i : ℕ) (hi : i ∈ s) : n-i ∈ s := by
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    have h := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, closed i hi hp⟩
  have range_bound (i : ℕ) (hi : i ∈ s) : i < n := (mem_Ico.mp (mem_filter.mp hi).1).2
  have parity : ∃ a : ℕ, n = 2*a+1 := by simpa [Odd, two_mul] using odd
  obtain ⟨a, ha⟩ := parity
  have upper_prod : (∏ i ∈ s.filter (fun i => ¬ (2*i<n)), f i) =
      ∏ i ∈ s.filter (fun i => 2*i<n), f (n-i) := by
    apply prod_bij' (fun i _ => n-i) (fun i _ => n-i)
    · intro i hi
      obtain ⟨hs, hu⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨flip i hs, by have := range_bound i hs; omega⟩
    · intro i hi
      obtain ⟨hs, hl⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨flip i hs, by have := range_bound i hs; omega⟩
    · intro i hi
      have := range_bound i (mem_filter.mp hi).1
      omega
    · intro i hi
      have := range_bound i (mem_filter.mp hi).1
      omega
    · intro i hi
      have := range_bound i (mem_filter.mp hi).1
      congr 1
      omega
  change (∏ i ∈ s, f i) = _
  rw [← prod_filter_mul_prod_filter_not s (fun i => 2*i<n) f, upper_prod,
    prod_mul_distrib]

private theorem paired_products_mod (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (odd : Odd n) (closed : ∀ i ∈ Ico 1 n, P i → P (n-i)) :
    (∏ i ∈ (Ico 1 n).filter P, (n+i)) ≡
      (∏ i ∈ (Ico 1 n).filter P, i) [MOD n^2] := by
  rw [cast_prod_pair n P odd closed (n+·), cast_prod_pair n P odd closed (fun i => i)]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  apply prod_congr rfl
  intro i hi
  have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
  have hs : n - i + i = n := Nat.sub_add_cancel h.le
  have hn : ((n : ℤ)) = (↑(n-i) : ℤ) + i := by exact_mod_cast hs.symm
  have he : (n+i)*(n+(n-i)) = i*(n-i)+2*(n^2) := by
    exact_mod_cast (show ((n : ℤ)+i)*((n : ℤ)+(↑(n-i) : ℤ)) =
      (i : ℤ)*(↑(n-i) : ℤ)+2*((n : ℤ)^2) by rw [← sub_eq_of_eq_add hn]; ring)
  have mod_pair : (n+i)*(n+(n-i)) ≡ i*(n-i) [MOD n^2] := by
    rw [he]
    have hzero : 2*(n^2) ≡ 0 [MOD n^2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (n^2) 2)
    simpa only [Nat.add_zero] using (Nat.ModEq.refl (i*(n-i))).add hzero
  simpa [Nat.cast_mul, Nat.cast_add] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod_pair

private theorem prod_shift (n : ℕ) (f : ℕ → ℕ) :
    ∏ i ∈ Ico 1 n, f i = ∏ i ∈ range (n-1), f (i+1) := by
  apply prod_bij' (s := Ico 1 n) (t := range (n-1)) (f := f)
    (g := fun i => f (i+1)) (fun i _ => i-1) (fun i _ => i+1)
  · intro i hi
    have := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  · intro i hi
    have := mem_range.mp hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi
    have := mem_Ico.mp hi
    omega
  · intro i hi
    omega
  · intro i hi
    have := mem_Ico.mp hi
    congr 1
    omega

private theorem choose_mul_prod (n : ℕ) (hn : 0 < n) :
    B n * (∏ i ∈ Ico 1 n, i) = ∏ i ∈ Ico 1 n, (n+i) := by
  rw [prod_shift n (fun i => i), prod_shift n (n+·)]
  rw [show B n = (n+(n-1)).choose (n-1) by unfold B; congr 1; omega]
  simp only [← Nat.factorial_eq_prod_range_add_one]
  rw [Nat.mul_comm, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  apply prod_congr rfl
  intro i hi
  omega

theorem babbage_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    B p ≡ 1 [MOD p^2] := by
  have odd := hp.odd_of_ne_two (by omega)
  have mod_prod := paired_products_mod p (fun _ => True) odd (by simp)
  simp only [Finset.filter_true] at mod_prod
  have cop : p.Coprime (∏ i ∈ Ico 1 p, i) := by
    rw [prod_shift p (fun i => i)]
    rw [← Nat.factorial_eq_prod_range_add_one]
    exact hp.coprime_factorial_of_lt (by omega)
  apply Nat.ModEq.cancel_right_of_coprime (cop.pow_left 2)
  simpa [choose_mul_prod p hp.pos] using mod_prod

private theorem multiples_prod (p m : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ i ∈ (Ico 1 (p*m)).filter (fun i => p ∣ i), (p * f (i/p)) =
      p ^ (Ico 1 m).card * ∏ i ∈ Ico 1 m, f i := by
  rw [← prod_const, ← prod_mul_distrib]
  apply prod_bij' (fun i _ => i/p) (fun i _ => p*i)
  · intro i hi
    obtain ⟨hmem, hdiv⟩ := mem_filter.mp hi
    have h := mem_Ico.mp hmem
    have heq := Nat.mul_div_cancel' hdiv
    apply mem_Ico.mpr
    constructor
    · by_contra! hlt
      change i/p < 1 at hlt
      have hz : i/p = 0 := Nat.lt_one_iff.mp hlt
      rw [hz, Nat.mul_zero] at heq
      omega
    · exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using h.2)
  · intro i hi
    have h := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Nat.mul_pos hp (by omega), Nat.mul_lt_mul_of_pos_left h.2 hp⟩, dvd_mul_right _ _⟩
  · intro i hi
    exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro i hi
    exact Nat.mul_div_cancel_left i hp
  · intro i hi
    rfl

private theorem split_multiples (p m : ℕ) (hp : 0 < p) :
    B (p*m) * (∏ i ∈ (Ico 1 (p*m)).filter (fun i => ¬p ∣ i), i) =
      B m * (∏ i ∈ (Ico 1 (p*m)).filter (fun i => ¬p ∣ i), (p*m+i)) := by
  by_cases hm : 0 < m
  · let s := Ico 1 (p*m)
    let unitDen := ∏ i ∈ s.filter (fun i => ¬p ∣ i), i
    let unitNum := ∏ i ∈ s.filter (fun i => ¬p ∣ i), (p*m+i)
    let factor := p ^ (Ico 1 m).card * ∏ i ∈ Ico 1 m, i
    have hden : (∏ i ∈ s.filter (fun i => p ∣ i), i) = factor := by
      unfold factor
      rw [← multiples_prod p m hp (fun i => i)]
      apply prod_congr rfl
      intro i hi
      exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm
    have hnum : (∏ i ∈ s.filter (fun i => p ∣ i), (p*m+i)) = B m * factor := by
      unfold factor
      rw [← mul_left_comm, choose_mul_prod m hm, ← multiples_prod p m hp (m+·)]
      apply prod_congr rfl
      intro i hi
      rw [Nat.mul_add, Nat.mul_div_cancel' (mem_filter.mp hi).2]
    have h := choose_mul_prod (p*m) (Nat.mul_pos hp hm)
    change B (p*m) * (∏ i ∈ s, i) = ∏ i ∈ s, (p*m+i) at h
    rw [← prod_filter_mul_prod_filter_not s (fun i => p ∣ i) (fun i => i),
      ← prod_filter_mul_prod_filter_not s (fun i => p ∣ i) (p*m+·), hden, hnum] at h
    change B (p*m) * (factor * unitDen) = B m * factor * unitNum at h
    have hfactor : 0 < factor := by
      apply Nat.mul_pos (pow_pos hp _)
      exact prod_pos fun i hi => by have := (mem_Ico.mp hi).1; omega
    apply Nat.eq_of_mul_eq_mul_right hfactor
    calc
      (B (p*m) * unitDen) * factor = B (p*m) * (factor * unitDen) := by ac_rfl
      _ = B m * factor * unitNum := h
      _ = (B m * unitNum) * factor := by ac_rfl
  · have : m = 0 := by omega
    simp [this]

theorem babbage_odd_multiple (p m a : ℕ) (hp : p.Prime)
    (odd : Odd (p*m)) (ha : p^a ∣ (p*m)^2) :
    B (p*m) ≡ B m [MOD p^a] := by
  let s := (Ico 1 (p*m)).filter (fun i => ¬p ∣ i)
  let den := ∏ i ∈ s, i
  let num := ∏ i ∈ s, (p*m+i)
  have hsymm (i : ℕ) (hi : i ∈ Ico 1 (p*m)) (hunit : ¬ p ∣ i) :
      ¬p ∣ p*m-i := by
    intro hd
    have hle := (mem_Ico.mp hi).2.le
    apply hunit
    have hd' := Nat.dvd_sub (dvd_mul_right p m) hd
    rwa [Nat.sub_sub_self hle] at hd'
  have hprod : num ≡ den [MOD p^a] :=
    (paired_products_mod (p*m) (fun i => ¬p ∣ i) odd hsymm).of_dvd ha
  have hco : (p^a).Coprime den := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro i hi
    exact hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
  apply Nat.ModEq.cancel_right_of_coprime hco
  have heq : B (p*m) * den = B m * num := split_multiples p m hp.pos
  rw [heq]
  exact hprod.mul_left _

theorem babbage_prime_square (p : ℕ) (hp : p.Prime) :
    (B (p^2) ≡ 1 [MOD p^4]) ↔ (B p ≡ 1 [MOD p^4]) := by
  by_cases hp2 : p = 2
  · subst p
    decide
  have h := babbage_odd_multiple p p 4 hp
    ((hp.odd_of_ne_two hp2).mul (hp.odd_of_ne_two hp2)) (by
      rw [← pow_two, ← pow_mul])
  rw [← pow_two] at h
  exact ⟨h.symm.trans, h.trans⟩

theorem mcintosh_sufficient (n : ℕ) (hn : 3 ≤ n)
    (h : n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p^2 ∧ B p ≡ 1 [MOD p^4]) :
    B n ≡ 1 [MOD n^2] := by
  rcases h with hp | ⟨p, hp, rfl, hpmod⟩
  · exact babbage_prime n hp hn
  · rw [← pow_mul]
    exact (babbage_prime_square p hp).mpr hpmod

private theorem babbage_double (m a : ℕ) (ha : 2^a ∣ 2*m) :
    B (2*m) ≡ B m [MOD 2^a] := by
  let s := (Ico 1 (2*m)).filter (fun i => ¬2 ∣ i)
  let den := ∏ i ∈ s, i
  let num := ∏ i ∈ s, (2*m+i)
  have hco : (2^a).Coprime den := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro i hi
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
  have hprod : num ≡ den [MOD 2^a] := by
    change (∏ i ∈ s, (2*m+i)) ≡ (∏ i ∈ s, i) [MOD 2^a]
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    apply prod_congr rfl
    intro i hi
    have hi := (Nat.modEq_zero_iff_dvd.mpr ha).add (Nat.ModEq.refl i)
    simpa only [Nat.zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff (2*m+i) (0+i) (2^a)).mpr hi
  apply Nat.ModEq.cancel_right_of_coprime hco
  have heq : B (2*m) * den = B m * num := split_multiples 2 m (by decide)
  rw [heq]
  exact hprod.mul_left _

private theorem central_binomial (n : ℕ) (hn : 0 < n) :
    (2*n).choose n = 2 * B n := by
  have hsymm := Nat.choose_symm (n := 2*n-1) (k := n-1) (by omega)
  rw [show 2*n-1-(n-1)=n by omega] at hsymm
  have h := Nat.choose_succ_succ (2*n-1) (n-1)
  rw [show (2*n-1).succ=2*n by omega, show (n-1).succ=n by omega, hsymm] at h
  simpa [B, two_mul] using h

private theorem babbage_odd_mod_two (m : ℕ) (hm : 0 < m) :
    B (2*m+1) ≡ 0 [MOD 2] := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold B
  rw [show 2*(2*m+1)-1 = 4*m+1 by omega, show 2*m+1-1=2*m by omega]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 4*m+1) (k := 2*m)
  rw [show (4*m+1)%2=1 by omega, show (2*m)%2=0 by omega,
    show (4*m+1)/2=2*m by omega, show (2*m)/2=m by omega,
    Nat.choose_zero_right, one_mul, central_binomial m hm] at h
  exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 (B m)))

private theorem babbage_mod_four_excluded (n : ℕ) (hn : 2 ≤ n) :
    ¬ (B n ≡ 1 [MOD 4]) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases htwo : n = 2
    · subst n
      decide
    intro h
    have hmodtwo : B n ≡ 1 [MOD 2] := h.of_dvd (by decide)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2*m ∨ n = 2*m+1 :=
      ⟨n/2, by omega⟩
    rcases hm with hm | hm
    · have hm2 : 2 ≤ m := by omega
      subst n
      by_cases hf : 4 ∣ 2*m
      · have red : B (2*m) ≡ B m [MOD 4] := babbage_double m 2 hf
        exact ih m (by omega) hm2 (red.symm.trans h)
      · have red : B (2*m) ≡ B m [MOD 2] := babbage_double m 1 (dvd_mul_right 2 m)
        obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2*k+1 := by
          refine ⟨m/2, ?_⟩
          have hf' : ¬ 4 ∣ 2*m := hf
          omega
        have zero : B m ≡ 0 [MOD 2] := hk ▸ babbage_odd_mod_two k (by omega)
        have bad : (0 : ℕ) ≡ 1 [MOD 2] := zero.symm.trans (red.symm.trans hmodtwo)
        exact (by decide : ¬ ((0 : ℕ) ≡ 1 [MOD 2])) bad
    · subst n
      have bad := (babbage_odd_mod_two m (by omega)).symm.trans hmodtwo
      exact (by decide : ¬ ((0 : ℕ) ≡ 1 [MOD 2])) bad

theorem mcintosh_even_excluded (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    ¬ (B n ≡ 1 [MOD n^2]) := by
  intro h
  apply babbage_mod_four_excluded n hn
  obtain ⟨m, hm⟩ := he
  have htwo : n = 2*m := by omega
  have hd : 4 ∣ n^2 := ⟨m^2, by rw [htwo, mul_pow]; rfl⟩
  exact h.of_dvd hd

theorem babbage_prime_power_mod_four (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    B (p^(k+2)) ≡ B p [MOD p^4] := by
  induction k with
  | zero =>
      have h := babbage_odd_multiple p p 4 hp
        ((hp.odd_of_ne_two hp2).mul (hp.odd_of_ne_two hp2)) (by
          rw [← pow_two, ← pow_mul])
      simpa only [zero_add, pow_two] using h
  | succ k ih =>
      have hpow : p * p^(k+2) = p^(k+1+2) := by rw [← pow_succ']
      have hd : p^4 ∣ (p * p^(k+2))^2 := by
        rw [hpow, ← pow_mul]
        exact pow_dvd_pow p (by omega)
      rw [← hpow]
      exact (babbage_odd_multiple p (p^(k+2)) 4 hp
        ((hp.odd_of_ne_two hp2).mul ((hp.odd_of_ne_two hp2).pow)) hd).trans ih

theorem mcintosh_prime_power_necessary (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : B (p^(k+2)) ≡ 1 [MOD (p^(k+2))^2]) :
    B p ≡ 1 [MOD p^4] := by
  apply (babbage_prime_power_mod_four p k hp hp2).symm.trans
  apply h.of_dvd
  rw [← pow_mul]
  exact pow_dvd_pow p (by omega)

#print axioms mcintosh_sufficient
#print axioms mcintosh_even_excluded
#print axioms mcintosh_prime_power_necessary
