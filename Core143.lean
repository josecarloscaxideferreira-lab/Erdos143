/-
  Core143.lean  --  independent re-proof, in core Lean 4.24 (no Mathlib), of the integer-arithmetic core of
  the construction in "A rational counterexample to the reciprocal-logarithmic assertion in Erdős 143".

  Points of a block are  a_n = D*n*P/r  with  P = p*q  and  r = P - 1;  everything is stated by cross-multiplication
  so that only Int/Nat arithmetic is needed.  These are NOT the repository's lemmas; they are re-statements of the
  paper's Lemmas 2.4 and 2.5 and of the separation / density / weight arithmetic.
-/

namespace Core143

/-- (Lemma 2.5, contrapositive form.)  Let `P = r + 1`.  If `D * |P*h - r*ℓ| ≤ r` (i.e. `|D*P*h/r - D*ℓ| ≤ 1`),
    then `ℓ` is congruent mod `P` to some `z` with `D*|z| ≤ r` (the exceptional set `B_{p,q}(D)`). -/
theorem excluded_class (D r h ℓ : Int) :
    D * (Int.natAbs ((r + 1) * h - r * ℓ) : Int) ≤ r →
    ∃ z : Int, D * (Int.natAbs z : Int) ≤ r ∧ (r + 1) ∣ (z - ℓ) := by
  intro hle
  refine ⟨(r + 1) * h - r * ℓ, hle, ?_⟩
  exact ⟨h - ℓ, by grind⟩

/-- (Lemma 2.4, the nonvanishing step.)  `p` prime (Euclid's property), `p ∤ v`, `p ∤ ℓ`, `p ≥ 2`
    imply `k*p - v*(p*q-1)*ℓ ≠ 0` for every integer `k`. -/
theorem nonvanishing (p q v ℓ k : Int) (hp : 2 ≤ p)
    (euclid : ∀ a b : Int, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hv : ¬ p ∣ v) (hl : ¬ p ∣ ℓ) :
    k * p - v * (p * q - 1) * ℓ ≠ 0 := by
  intro h0
  have h1 : p ∣ v * (p * q - 1) * ℓ := ⟨k, by grind⟩
  rcases euclid _ _ h1 with h2 | h2
  · rcases euclid _ _ h2 with h3 | h3
    · exact hv h3
    · -- p ∣ p*q - 1  and  p ∣ p*q  give  p ∣ 1
      have h4 : p ∣ p * q - (p * q - 1) := Int.dvd_sub (Int.dvd_mul_right p q) h3
      have e1 : p * q - (p * q - 1) = 1 := by grind
      have h5 : p ∣ (1 : Int) := by rw [e1] at h4; exact h4
      have := Int.le_of_dvd (by decide) h5
      omega
  · exact hl h2

/-- The identity behind (2.6):  `k*a - D*ℓ` has numerator `c*q*(k*p - v*ℓ*r)` when `D = v*q*c`, `P = p*q`, `r = P-1`,
    where `a = c*P/r`.   (numerator of `k*a - D*ℓ` over `r`) -/
theorem numerator_identity (k c p q v ℓ : Int) :
    k * (c * (p * q)) - (v * q * c) * ℓ * (p * q - 1) = c * q * (k * p - v * ℓ * (p * q - 1)) := by
  grind

/-- (Lemma 2.4, the margin.)  If `c*q > 4*r` (i.e. `a/p > 4`) and `k*p - v*ℓ*r ≠ 0`, then
    `|k*a - D*ℓ| > 4`, i.e. `4*r < |numerator|`. -/
theorem margin_over_four (k c p q v ℓ r : Int) (hr : r = p * q - 1) (hc : 0 < c) (hq : 0 < q)
    (hbig : 4 * r < c * q) (hne : k * p - v * ℓ * r ≠ 0) :
    4 * r < (Int.natAbs (k * (c * (p * q)) - (v * q * c) * ℓ * r) : Int) := by
  subst hr
  rw [numerator_identity]
  have hm : 1 ≤ (Int.natAbs (k * p - v * ℓ * (p * q - 1)) : Int) := by omega
  have hcq : 0 < c * q := Int.mul_pos hc hq
  rw [Int.natAbs_mul]
  push_cast
  have hnat : ((Int.natAbs (c * q) : Int)) = c * q := Int.natAbs_of_nonneg (Int.le_of_lt hcq)
  rw [hnat]
  have := Int.mul_le_mul_of_nonneg_left hm (Int.le_of_lt hcq)
  omega

/-- (Separation of a new point from an old one.)  Old point `a = A/B` (`B ≥ 1`), new point `a' = m + m/r`.
    Hypothesis (2.12) with `ℓ = n`:  `|k*a - m| > 1`, i.e. `B < |k*A - m*B|`.  Displacement condition: `m*B < r`.
    Conclusion:  `|k*a - a'| > 1`, i.e. `B*r < |k*A*r - B*m*(r+1)|`. -/
theorem separate_from_old (A B m r k : Int) (hB : 1 ≤ B) (hm : 0 ≤ m) (hr : 0 < r)
    (hdisp : m * B < r) (h : B < (Int.natAbs (k * A - m * B) : Int)) :
    B * r < (Int.natAbs (k * A * r - B * m * (r + 1)) : Int) := by
  have hBm : 0 ≤ B * m := Int.mul_nonneg (by omega) hm
  have e : k * A * r - B * m * (r + 1) = r * (k * A - m * B) - B * m := by grind
  rw [e]
  rcases Int.lt_or_gt_of_ne (show k * A - m * B ≠ 0 by intro h0; rw [h0] at h; simp at h; omega) with hneg | hpos
  · have h1 : k * A - m * B ≤ -(B + 1) := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hr)
    have h3 : r * -(B + 1) = -(r * B) - r := by grind
    have h4 : m * B = B * m := Int.mul_comm m B
    have h5 : B * r = r * B := Int.mul_comm B r
    omega
  · have h1 : B + 1 ≤ k * A - m * B := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hr)
    have h3 : r * (B + 1) = r * B + r := by grind
    have h4 : m * B = B * m := Int.mul_comm m B
    have h5 : B * r = r * B := Int.mul_comm B r
    omega


/-- (The opposite direction.)  An old point `a = A/B ≤ M`, and a new point `a' = m(r+1)/r > M+1`.
    Then for every `k ≥ 1`:  `k*a' - a > 1`, i.e. `r*B < k*(m*(r+1))*B - A*r`. -/
theorem exceed_old (A B M m r k : Int) (hB : 1 ≤ B) (hr : 0 < r) (hm : 0 ≤ m)
    (hA : A ≤ M * B) (hk : 1 ≤ k) (hbig : (M + 1) * r < m * (r + 1)) :
    r * B < k * (m * (r + 1)) * B - A * r := by
  have h0 : 0 ≤ m * (r + 1) := Int.mul_nonneg hm (by omega)
  have hk' : 1 * (m * (r + 1)) ≤ k * (m * (r + 1)) := Int.mul_le_mul_of_nonneg_right hk h0
  have h1 : (1 * (m * (r + 1))) * B ≤ (k * (m * (r + 1))) * B :=
    Int.mul_le_mul_of_nonneg_right hk' (by omega)
  have h2 : ((M + 1) * r) * B < (m * (r + 1)) * B := Int.mul_lt_mul_of_pos_right hbig (by omega)
  have h3 : A * r ≤ (M * B) * r := Int.mul_le_mul_of_nonneg_right hA (Int.le_of_lt hr)
  have e1 : (M + 1) * r * B = M * B * r + r * B := by grind
  have e2 : 1 * (m * (r + 1)) * B = m * (r + 1) * B := by grind
  have e3 : B * r = r * B := Int.mul_comm B r
  omega

/-- (New point against an old point of an EARLIER ROUND.)  Old point `a = c*P'/r'` with `P' = p'*q'`, `r' = P'-1`,
    new grid `D = v*q'*c`, new label `n` with `p' ∤ v`, `p' ∤ n`, `p'` prime, margin `4 r' < c q'`, new point
    `a_new = m(r+1)/r` with `m = D*n` and displacement `m*r' < r`.  Then `|k*a - a_new| > 1` for EVERY integer `k`. -/
theorem prev_round_separation (c p' q' v n r k : Int) (hp : 2 ≤ p')
    (euclid : ∀ a b : Int, p' ∣ a * b → p' ∣ a ∨ p' ∣ b)
    (hv : ¬ p' ∣ v) (hn : ¬ p' ∣ n) (hv0 : 0 < v) (hn0 : 0 < n) (hc : 0 < c) (hq : 0 < q')
    (hbig : 4 * (p' * q' - 1) < c * q') (hr : 0 < r)
    (hdisp : (v * q' * c * n) * (p' * q' - 1) < r) :
    (p' * q' - 1) * r < (Int.natAbs (k * (c * (p' * q')) * r
        - (p' * q' - 1) * (v * q' * c * n) * (r + 1)) : Int) := by
  have hne := nonvanishing p' q' v n k hp euclid hv hn
  have hne' : k * p' - v * n * (p' * q' - 1) ≠ 0 := by
    intro h; apply hne; rw [← h]; grind
  have hm := margin_over_four k c p' q' v n (p' * q' - 1) rfl hc hq hbig hne'
  have hr' : 1 ≤ p' * q' - 1 := by
    have : 2 ≤ p' * q' := by
      have := Int.mul_le_mul hp (show (1 : Int) ≤ q' by omega) (by omega) (by omega)
      omega
    omega
  have hm0 : 0 ≤ v * q' * c * n :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hv0) (Int.le_of_lt hq)) (Int.le_of_lt hc))
      (Int.le_of_lt hn0)
  have h1 : (p' * q' - 1) < (Int.natAbs (k * (c * (p' * q')) - (v * q' * c) * n * (p' * q' - 1)) : Int) := by omega
  exact separate_from_old (c * (p' * q')) (p' * q' - 1) (v * q' * c * n) r k hr' hm0 hr hdisp
    (by simpa [Int.mul_assoc] using h1)

/-- Reducing a fraction does not change the strict inequality `B < |k*A - m*B|`:  with `A = s*A'`, `B = s*B'`,
    `s ≥ 1`:  `s*B' < |k*(s*A') - m*(s*B')|`  implies  `B' < |k*A' - m*B'|`. -/
theorem reduce_hyp (s A' B' m k : Int) (hs : 1 ≤ s)
    (h : s * B' < (Int.natAbs (k * (s * A') - m * (s * B')) : Int)) :
    B' < (Int.natAbs (k * A' - m * B') : Int) := by
  have e : k * (s * A') - m * (s * B') = s * (k * A' - m * B') := by grind
  rw [e, Int.natAbs_mul] at h
  push_cast at h
  have hs0 : (Int.natAbs s : Int) = s := Int.natAbs_of_nonneg (by omega)
  rw [hs0] at h
  exact Int.lt_of_mul_lt_mul_left h (by omega)

/-- The core inequality of the earlier-round case (unreduced denominator `r' = p'q' - 1`). -/
theorem prev_round_core (c p' q' v n k : Int) (hp : 2 ≤ p')
    (euclid : ∀ a b : Int, p' ∣ a * b → p' ∣ a ∨ p' ∣ b)
    (hv : ¬ p' ∣ v) (hn : ¬ p' ∣ n) (hc : 0 < c) (hq : 0 < q')
    (hbig : 4 * (p' * q' - 1) < c * q') :
    (p' * q' - 1) < (Int.natAbs (k * (c * (p' * q')) - (v * q' * c * n) * (p' * q' - 1)) : Int) := by
  have hne := nonvanishing p' q' v n k hp euclid hv hn
  have hne' : k * p' - v * n * (p' * q' - 1) ≠ 0 := by
    intro h; apply hne; rw [← h]; grind
  have hm := margin_over_four k c p' q' v n (p' * q' - 1) rfl hc hq hbig hne'
  have hr' : 1 ≤ p' * q' - 1 := by
    have : 2 ≤ p' * q' := by
      have := Int.mul_le_mul hp (show (1 : Int) ≤ q' by omega) (by omega) (by omega)
      omega
    omega
  omega

/-- (Earlier-round case, exactly as used in the paper.)  The old point `a = c*P'/r'` may be written in lowest terms
    `A'/B'` (`c*P' = s*A'`, `r' = s*B'`).  If the displacement condition holds for the REDUCED denominator,
    `m*B' < r`, then `|k*a - a_new| > 1` for every integer `k`:  `B'*r < |k*A'*r - B'*m*(r+1)|`. -/
theorem prev_round_separation_reduced (c p' q' v n r k s A' B' : Int) (hp : 2 ≤ p')
    (euclid : ∀ a b : Int, p' ∣ a * b → p' ∣ a ∨ p' ∣ b)
    (hv : ¬ p' ∣ v) (hn : ¬ p' ∣ n) (hv0 : 0 < v) (hn0 : 0 < n) (hc : 0 < c) (hq : 0 < q')
    (hbig : 4 * (p' * q' - 1) < c * q') (hr : 0 < r)
    (hs : 1 ≤ s) (hA : c * (p' * q') = s * A') (hB : p' * q' - 1 = s * B') (hB1 : 1 ≤ B')
    (hdisp : (v * q' * c * n) * B' < r) :
    B' * r < (Int.natAbs (k * A' * r - B' * (v * q' * c * n) * (r + 1)) : Int) := by
  have h1 := prev_round_core c p' q' v n k hp euclid hv hn hc hq hbig
  rw [hA, hB] at h1
  have h2 := reduce_hyp s A' B' (v * q' * c * n) k hs h1
  have hm0 : 0 ≤ v * q' * c * n :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hv0) (Int.le_of_lt hq)) (Int.le_of_lt hc))
      (Int.le_of_lt hn0)
  exact separate_from_old A' B' (v * q' * c * n) r k hB1 hm0 hr hdisp h2

/-- (New point against a point of an EARLIER BLOCK IN THE SAME ROUND, same grid `D`.)  Old point
    `a_j = D*n_j*(r_j+1)/r_j`, new label `n` with `n ∉ B_{p_j,q_j}(D)`, i.e. no `z` with `D|z| ≤ r_j` and
    `(r_j+1) ∣ z - n`; new point `a_new = m(r+1)/r`, `m = D*n`, displacement `m*r_j < r`.
    Then `|k*a_j - a_new| > 1` for every integer `k`. -/
theorem same_round_separation (D nj n rj r k : Int) (hD : 1 ≤ D) (hm : 0 ≤ D * n) (hrj : 1 ≤ rj) (hr : 0 < r)
    (hnot : ∀ z : Int, D * (Int.natAbs z : Int) ≤ rj → ¬ (rj + 1) ∣ (z - n))
    (hdisp : (D * n) * rj < r) :
    rj * r < (Int.natAbs (k * (D * nj * (rj + 1)) * r - rj * (D * n) * (r + 1)) : Int) := by
  have hex : ¬ (D * (Int.natAbs ((rj + 1) * (k * nj) - rj * n) : Int) ≤ rj) := by
    intro hle
    obtain ⟨z, hz, hdvd⟩ := excluded_class D rj (k * nj) n hle
    exact hnot z hz hdvd
  have hlt : rj < D * (Int.natAbs ((rj + 1) * (k * nj) - rj * n) : Int) := by omega
  have e : k * (D * nj * (rj + 1)) - (D * n) * rj = D * ((rj + 1) * (k * nj) - rj * n) := by grind
  have hD0 : 0 ≤ D := by omega
  have habs : (Int.natAbs (k * (D * nj * (rj + 1)) - (D * n) * rj) : Int)
      = D * (Int.natAbs ((rj + 1) * (k * nj) - rj * n) : Int) := by
    rw [e, Int.natAbs_mul]; push_cast
    rw [Int.natAbs_of_nonneg hD0]
  exact separate_from_old (D * nj * (rj + 1)) rj (D * n) r k hrj hm hr hdisp
    (by rw [habs]; exact hlt)

/-- The core inequality of the same-round case (unreduced denominator `r_j`). -/
theorem same_round_core (D nj n rj k : Int) (hD : 1 ≤ D)
    (hnot : ∀ z : Int, D * (Int.natAbs z : Int) ≤ rj → ¬ (rj + 1) ∣ (z - n)) :
    rj < (Int.natAbs (k * (D * nj * (rj + 1)) - (D * n) * rj) : Int) := by
  have hex : ¬ (D * (Int.natAbs ((rj + 1) * (k * nj) - rj * n) : Int) ≤ rj) := by
    intro hle
    obtain ⟨z, hz, hdvd⟩ := excluded_class D rj (k * nj) n hle
    exact hnot z hz hdvd
  have hlt : rj < D * (Int.natAbs ((rj + 1) * (k * nj) - rj * n) : Int) := by omega
  have e : k * (D * nj * (rj + 1)) - (D * n) * rj = D * ((rj + 1) * (k * nj) - rj * n) := by grind
  have hD0 : 0 ≤ D := by omega
  rw [e, Int.natAbs_mul]; push_cast
  rw [Int.natAbs_of_nonneg hD0]
  exact hlt

/-- (Same-round case with the REDUCED denominator, as used in the paper.)  `D*n_j*P_j = s*A'`, `r_j = s*B'`;
    displacement `m*B' < r` with `m = D*n`.  Then `B'*r < |k*A'*r - B'*m*(r+1)|` for every integer `k`. -/
theorem same_round_separation_reduced (D nj n rj r k s A' B' : Int) (hD : 1 ≤ D) (hn0 : 0 ≤ n) (hr : 0 < r)
    (hnot : ∀ z : Int, D * (Int.natAbs z : Int) ≤ rj → ¬ (rj + 1) ∣ (z - n))
    (hs : 1 ≤ s) (hA : D * nj * (rj + 1) = s * A') (hB : rj = s * B') (hB1 : 1 ≤ B')
    (hdisp : (D * n) * B' < r) :
    B' * r < (Int.natAbs (k * A' * r - B' * (D * n) * (r + 1)) : Int) := by
  subst hB
  have h1 := same_round_core D nj n (s * B') k hD hnot
  rw [hA] at h1
  have h2 := reduce_hyp s A' B' (D * n) k hs h1
  have hm0 : 0 ≤ D * n := Int.mul_nonneg (by omega) hn0
  exact separate_from_old A' B' (D * n) r k hB1 hm0 hr hdisp h2

/-- (Same block.)  For `n, n'` with `k*n ≠ n'`: `|k*a_n - a_{n'}| > 1` , i.e. `r < |k*(D*n*P) - D*n'*P|`,
    provided `D ≥ 1` and `P = r + 1`. -/
theorem same_block (D n n' k r : Int) (hD : 1 ≤ D) (hr : 0 < r) (hne : k * n - n' ≠ 0) :
    r < (Int.natAbs (k * (D * n * (r + 1)) - D * n' * (r + 1)) : Int) := by
  have e : k * (D * n * (r + 1)) - D * n' * (r + 1) = D * (r + 1) * (k * n - n') := by grind
  rw [e, Int.natAbs_mul]
  push_cast
  have hDr : 0 < D * (r + 1) := Int.mul_pos (by omega) (by omega)
  have hnat : ((Int.natAbs (D * (r + 1)) : Int)) = D * (r + 1) := Int.natAbs_of_nonneg (Int.le_of_lt hDr)
  rw [hnat]
  have hm : 1 ≤ (Int.natAbs (k * n - n') : Int) := by omega
  have := Int.mul_le_mul_of_nonneg_left hm (Int.le_of_lt hDr)
  have h5 : D * (r + 1) ≥ r + 1 := by
    have := Int.mul_le_mul_of_nonneg_right hD (show (0 : Int) ≤ r + 1 by omega)
    omega
  omega

/-- (Lemma 2.5, density.)  The exceptional set `{z : |z| ≤ r/D}` has `2*(r/D)+1` elements, and
    `(2*(r/D)+1)*D ≤ 3*P` when `P ≥ 2*D`  (so density `≤ 3/D` in `Z/P`). -/
theorem exceptional_density (D r : Nat) (hD : 0 < D) (hP : 2 * D ≤ r + 1) :
    (2 * (r / D) + 1) * D ≤ 3 * (r + 1) := by
  have h1 : (r / D) * D ≤ r := Nat.div_mul_le_self r D
  have h2 : (2 * (r / D) + 1) * D = 2 * ((r / D) * D) + D := by grind
  omega

/-- (Weight arithmetic.)  `J = D/12 ≥ D/24` for `D ≥ 24`, so `J*(1/(24 D)) ≥ 1/576`:  `24*J ≥ D`,
    hence `24*J*24 ≥ 24*D`, i.e. `J/(24*D) ≥ 1/576` after dividing out. -/
theorem blocks_per_round (D : Nat) (hD : 24 ≤ D) : D ≤ 24 * (D / 12) := by omega

/-- (Density of the periodic set, (2.11).)  `99/100 - 1/4 = 37/50 > 2/3`. -/
theorem density_margin : 2 * 50 < 3 * 37 := by decide

/-- (Selection constant.)  `(2/3) * (1/4) = 1/6`. -/
theorem selection_constant : 2 * 1 * 6 = 3 * 4 * 1 := by decide


/-! ### Negative controls: the hypotheses are really needed (the kernel evaluates concrete instances). -/

/-- Without the displacement condition `m*B < r` the conclusion of `separate_from_old` fails:
    `B=1, A=5, k=1, m=3, r=2`.  Hypothesis `B < |k*A - m*B|` holds (`1 < 2`) but `B*r < |k*A*r - B*m*(r+1)|`
    does not (`2 < 1` is false). -/
example : ((1 : Int) < (Int.natAbs (1 * 5 - 3 * 1) : Int)) ∧
    ¬ ((1 : Int) * 2 < (Int.natAbs (1 * 5 * 2 - 1 * 3 * (2 + 1)) : Int)) := by decide

/-- Without `p ∤ ℓ` the nonvanishing claim fails: `p = 2, q = 1, v = 1, ℓ = 2, k = 1` gives `0`. -/
example : (1 : Int) * 2 - 1 * (2 * 1 - 1) * 2 = 0 := by decide

/-- Without `k*n ≠ n'` the same-block claim fails: `k*n = n'` makes the numerator `0`. -/
example : (2 : Int) * (1 * 3 * (4 + 1)) - 1 * 6 * (4 + 1) = 0 := by decide

/-- A concrete instance of the density bound: `D = 48`, `r + 1 = P = 96`: `(2*(95/48)+1)*48 = 144 ≤ 3*96 = 288`. -/
example : (2 * (95 / 48) + 1) * 48 ≤ 3 * 96 := by decide

/-! ### Assembly layer: separation of a new point from every point of an existing configuration -/

/-- A rational point `num/den`. -/
structure Pt where
  num : Int
  den : Int

/-- `a.Sep b` : `|k*a - b| > 1` for every integer `k ≥ 1`, in cross-multiplied form. -/
def Pt.Sep (a b : Pt) : Prop :=
  ∀ k : Int, 1 ≤ k → a.den * b.den < (Int.natAbs (k * a.num * b.den - b.num * a.den) : Int)

/-- Separation in both orders. -/
def Pt.SepBoth (a b : Pt) : Prop := a.Sep b ∧ b.Sep a

theorem Pt.SepBoth.symm {a b : Pt} (h : a.SepBoth b) : b.SepBoth a := ⟨h.2, h.1⟩

/-- The new point `m + m/r = m*(r+1)/r`. -/
def newPt (m r : Int) : Pt := ⟨m * (r + 1), r⟩

/-- Both directions of separation of an old point `A/B` from the new point, given: the displacement condition
    `m*B < r`, the size condition `(M+1)*r < m*(r+1)` with `A/B ≤ M`, and the hypothesis `B < |k*A - m*B|` for all `k`. -/
theorem sepBoth_new (A B m r M : Int) (hB : 1 ≤ B) (hr : 0 < r) (hm : 0 ≤ m)
    (hdisp : m * B < r) (hA : A ≤ M * B) (hbig : (M + 1) * r < m * (r + 1))
    (h : ∀ k : Int, B < (Int.natAbs (k * A - m * B) : Int)) :
    Pt.SepBoth ⟨A, B⟩ (newPt m r) := by
  constructor
  · intro k _
    show B * r < (Int.natAbs (k * A * r - (m * (r + 1)) * B) : Int)
    have := separate_from_old A B m r k hB hm hr hdisp (h k)
    have e : k * A * r - (m * (r + 1)) * B = k * A * r - B * m * (r + 1) := by grind
    rw [e]; exact this
  · intro k hk
    show r * B < (Int.natAbs (k * (m * (r + 1)) * B - A * r) : Int)
    have := exceed_old A B M m r k hB hr hm hA hk hbig
    have hrB : 0 < r * B := Int.mul_pos hr (by omega)
    have hpos : 0 ≤ k * (m * (r + 1)) * B - A * r := by omega
    rw [Int.natAbs_of_nonneg hpos]; exact this

/-- Extracting the hypothesis `B' < |k*A' - m*B'|` in the EARLIER-ROUND case (`m = D*n`, `D = v*q'*c`). -/
theorem prev_round_h (c p' q' v n k s A' B' : Int) (hp : 2 ≤ p')
    (euclid : ∀ a b : Int, p' ∣ a * b → p' ∣ a ∨ p' ∣ b)
    (hv : ¬ p' ∣ v) (hn : ¬ p' ∣ n) (hc : 0 < c) (hq : 0 < q')
    (hbig : 4 * (p' * q' - 1) < c * q')
    (hs : 1 ≤ s) (hA : c * (p' * q') = s * A') (hB : p' * q' - 1 = s * B') :
    B' < (Int.natAbs (k * A' - (v * q' * c * n) * B') : Int) := by
  have h1 := prev_round_core c p' q' v n k hp euclid hv hn hc hq hbig
  rw [hA, hB] at h1
  exact reduce_hyp s A' B' (v * q' * c * n) k hs h1

/-- Extracting the hypothesis in the SAME-ROUND case (`m = D*n`). -/
theorem same_round_h (D nj n rj k s A' B' : Int) (hD : 1 ≤ D)
    (hnot : ∀ z : Int, D * (Int.natAbs z : Int) ≤ rj → ¬ (rj + 1) ∣ (z - n))
    (hs : 1 ≤ s) (hA : D * nj * (rj + 1) = s * A') (hB : rj = s * B') :
    B' < (Int.natAbs (k * A' - (D * n) * B') : Int) := by
  subst hB
  have h1 := same_round_core D nj n (s * B') k hD hnot
  rw [hA] at h1
  exact reduce_hyp s A' B' (D * n) k hs h1

/-- Common denominator: from `r < |X|` get `r*r < |X*r|`. -/
theorem common_den_sep (X r : Int) (hr : 0 < r) (h : r < (Int.natAbs X : Int)) :
    r * r < (Int.natAbs (X * r) : Int) := by
  rw [Int.natAbs_mul]; push_cast
  have hnat : (Int.natAbs r : Int) = r := Int.natAbs_of_nonneg (Int.le_of_lt hr)
  rw [hnat]
  exact Int.mul_lt_mul_of_pos_right h hr

/-- The three kinds of old point of the paper, each carrying exactly the hypotheses used in the proof of Prop. 2.3. -/
inductive OldOK (D n r : Int) (a : Pt) : Prop
  /-- A point of an earlier round (private prime `p'`, auxiliary prime `q'`; `D = v*q'*c` with `c = D_old*n_old`). -/
  | prev (c p' q' v s A' B' M : Int) (hp : 2 ≤ p')
      (euclid : ∀ x y : Int, p' ∣ x * y → p' ∣ x ∨ p' ∣ y)
      (hv : ¬ p' ∣ v) (hn : ¬ p' ∣ n) (hv0 : 0 < v) (hn0 : 0 < n) (hc : 0 < c) (hq : 0 < q')
      (hbig : 4 * (p' * q' - 1) < c * q') (hr : 0 < r)
      (hs : 1 ≤ s) (hA : c * (p' * q') = s * A') (hB : p' * q' - 1 = s * B') (hB1 : 1 ≤ B')
      (hD : D = v * q' * c)
      (hdisp : (D * n) * B' < r) (hM0 : 0 ≤ M) (hMA : A' ≤ M * B')
      (hMbig : (M + 1) * r < (D * n) * (r + 1))
      (ha : a = ⟨A', B'⟩) : OldOK D n r a
  /-- A point of an earlier block of the same round (same grid `D`, `n` outside the exceptional class). -/
  | same (nj rj s A' B' M : Int) (hD1 : 1 ≤ D) (hn0 : 0 ≤ n) (hr : 0 < r)
      (hnot : ∀ z : Int, D * (Int.natAbs z : Int) ≤ rj → ¬ (rj + 1) ∣ (z - n))
      (hs : 1 ≤ s) (hA : D * nj * (rj + 1) = s * A') (hB : rj = s * B') (hB1 : 1 ≤ B')
      (hdisp : (D * n) * B' < r) (hM0 : 0 ≤ M) (hMA : A' ≤ M * B')
      (hMbig : (M + 1) * r < (D * n) * (r + 1))
      (ha : a = ⟨A', B'⟩) : OldOK D n r a
  /-- Another point of the SAME block (same denominator `r`; labels related by no integer multiple). -/
  | block (nj : Int) (hD1 : 1 ≤ D) (hr : 0 < r)
      (hne : ∀ k : Int, 1 ≤ k → k * n - nj ≠ 0 ∧ k * nj - n ≠ 0)
      (ha : a = ⟨D * nj * (r + 1), r⟩) : OldOK D n r a

/-- Every old point of any of the three kinds is separated, in both orders, from the new point `D*n*(r+1)/r`. -/
theorem OldOK.sepBoth {D n r : Int} {a : Pt} (h : OldOK D n r a) : a.SepBoth (newPt (D * n) r) := by
  cases h with
  | prev c p' q' v s A' B' M hp euclid hv hn hv0 hn0 hc hq hbig hr hs hA hB hB1 hD hdisp hM0 hMA hMbig ha =>
    subst ha
    have hm0 : 0 ≤ D * n := by
      subst hD
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hv0) (Int.le_of_lt hq))
        (Int.le_of_lt hc)) (Int.le_of_lt hn0)
    refine sepBoth_new A' B' (D * n) r M hB1 hr hm0 hdisp hMA hMbig (fun k => ?_)
    subst hD
    exact prev_round_h c p' q' v n k s A' B' hp euclid hv hn hc hq hbig hs hA hB
  | same nj rj s A' B' M hD1 hn0 hr hnot hs hA hB hB1 hdisp hM0 hMA hMbig ha =>
    subst ha
    have hm0 : 0 ≤ D * n := Int.mul_nonneg (by omega) hn0
    exact sepBoth_new A' B' (D * n) r M hB1 hr hm0 hdisp hMA hMbig
      (fun k => same_round_h D nj n rj k s A' B' hD1 hnot hs hA hB)
  | block nj hD1 hr hne ha =>
    subst ha
    constructor
    · intro k hk
      show r * r < (Int.natAbs (k * (D * nj * (r + 1)) * r - (D * n * (r + 1)) * r) : Int)
      have h1 := same_block D nj n k r hD1 hr (hne k hk).2
      have e : k * (D * nj * (r + 1)) * r - (D * n * (r + 1)) * r
          = (k * (D * nj * (r + 1)) - D * n * (r + 1)) * r := by grind
      rw [e]; exact common_den_sep _ r hr h1
    · intro k hk
      show r * r < (Int.natAbs (k * (D * n * (r + 1)) * r - (D * nj * (r + 1)) * r) : Int)
      have h1 := same_block D n nj k r hD1 hr (hne k hk).1
      have e : k * (D * n * (r + 1)) * r - (D * nj * (r + 1)) * r
          = (k * (D * n * (r + 1)) - D * nj * (r + 1)) * r := by grind
      rw [e]; exact common_den_sep _ r hr h1

/-- THE INDUCTION STEP.  If the existing configuration `F` is pairwise separated and every point of `F` is of one of
    the three kinds above relative to the new point, then the configuration extended by the new point is pairwise
    separated (in both orders, for every integer multiplier `k ≥ 1`). -/
theorem extend_sep (F : List Pt) (D n r : Int)
    (hF : F.Pairwise Pt.SepBoth) (hall : ∀ a ∈ F, OldOK D n r a) :
    (newPt (D * n) r :: F).Pairwise Pt.SepBoth := by
  rw [List.pairwise_cons]
  exact ⟨fun a ha => (OldOK.sepBoth (hall a ha)).symm, hF⟩

/-! ### Non-vacuity and a negative control for the assembly layer -/

/-- The hypotheses of the same-block case are satisfiable: `D = 48`, `r = 1000`, labels `2` and `3`
    (neither divides a multiple of the other). -/
example : OldOK 48 3 1000 ⟨48 * 2 * (1000 + 1), 1000⟩ :=
  OldOK.block 2 (by decide) (by decide) (by intro k hk; constructor <;> omega) rfl

/-- ... and the conclusion is then genuinely true for that instance (it is the theorem, evaluated). -/
example : Pt.SepBoth ⟨48 * 2 * (1000 + 1), 1000⟩ (newPt (48 * 3) 1000) :=
  OldOK.sepBoth (OldOK.block 2 (by decide) (by decide) (by intro k hk; constructor <;> omega) rfl)

/-- Negative control: if the labels are related by a multiple (`2 = 2*1`), separation FAILS at `k = 2`,
    so the `hne` hypothesis of the block case cannot be dropped. -/
example : ¬ Pt.Sep ⟨48 * 1 * (1000 + 1), 1000⟩ (newPt (48 * 2) 1000) := by
  intro h
  have := h 2 (by decide)
  revert this
  decide

/-! ### Bounded denominators force primitivity (the key step of the "unbounded denominators" proposition). -/

/-- Two points with the SAME denominator `q > 0` and numerators `X`, `Y = k*X` (`k ≥ 1`) are NOT separated:
    `|k*(X/q) - Y/q| = 0`.  Hence, in a dilation-separated set whose points all have denominator `q`,
    no numerator divides another: the integer set of numerators is primitive. -/
theorem same_den_multiple_not_sep (X Y q k : Int) (hq : 0 < q) (hk : 1 ≤ k) (hY : Y = k * X) :
    ¬ Pt.Sep ⟨X, q⟩ ⟨Y, q⟩ := by
  intro h
  have h2 : q * q < (Int.natAbs (k * X * q - Y * q) : Int) := h k hk
  have e : k * X * q - Y * q = 0 := by subst hY; grind
  rw [e] at h2
  have hqq : 0 < q * q := Int.mul_pos hq hq
  simp at h2
  omega

/-- Contrapositive form: separated points with a common denominator have non-dividing numerators. -/
theorem sep_same_den_primitive (X Y q k : Int) (hq : 0 < q) (hk : 1 ≤ k)
    (h : Pt.Sep ⟨X, q⟩ ⟨Y, q⟩) : Y ≠ k * X :=
  fun hY => same_den_multiple_not_sep X Y q k hq hk hY h

/-- Concrete instance: numerators 3 and 6 over the common denominator 7 (`6 = 2*3`) are not separated. -/
example : ¬ Pt.Sep ⟨3, 7⟩ ⟨6, 7⟩ := same_den_multiple_not_sep 3 6 7 2 (by decide) (by decide) (by decide)

end Core143

#print axioms Core143.excluded_class
#print axioms Core143.nonvanishing
#print axioms Core143.numerator_identity
#print axioms Core143.margin_over_four
#print axioms Core143.separate_from_old
#print axioms Core143.same_block
#print axioms Core143.exceptional_density
#print axioms Core143.blocks_per_round
#print axioms Core143.exceed_old
#print axioms Core143.prev_round_separation
#print axioms Core143.same_round_separation
#print axioms Core143.reduce_hyp
#print axioms Core143.prev_round_core
#print axioms Core143.prev_round_separation_reduced
#print axioms Core143.same_round_core
#print axioms Core143.same_round_separation_reduced
#print axioms Core143.sepBoth_new
#print axioms Core143.prev_round_h
#print axioms Core143.same_round_h
#print axioms Core143.common_den_sep
#print axioms Core143.OldOK.sepBoth
#print axioms Core143.extend_sep
#print axioms Core143.same_den_multiple_not_sep
#print axioms Core143.sep_same_den_primitive
