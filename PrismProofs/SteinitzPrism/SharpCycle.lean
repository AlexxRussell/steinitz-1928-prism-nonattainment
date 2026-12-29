module

public import PrismProofs.SteinitzPrism.PrismGeometry

@[expose] public section

/-! Seven rational steps on the semicircle. Their smallest consecutive
dot product exceeds 9/10. Further even steps leave the endpoint fixed.
This gives a stronger uniform cyclic bound for every n at least seven. -/
namespace SteinitzPrism
open Finset
noncomputable section

def sharpVec (j : ℕ) : ℝ × ℝ :=
  match j with
  | 0 => (1, 0)
  | 1 => (1540 / 1709, 741 / 1709)
  | 2 => (280 / 449, 351 / 449)
  | 3 => (1495 / 6697, 6528 / 6697)
  | 4 => (-1495 / 6697, 6528 / 6697)
  | 5 => (-280 / 449, 351 / 449)
  | 6 => (-1540 / 1709, 741 / 1709)
  | _ => (-1, 0)

def signedSharpVec (j : ℕ) : ℝ × ℝ :=
  let v := sharpVec j
  if j % 2 = 0 then v else (-v.1, -v.2)

theorem signedSharpVec_norm_sq (j : ℕ) :
    (signedSharpVec j).1 ^ 2 + (signedSharpVec j).2 ^ 2 = 1 := by
  unfold signedSharpVec
  match j with
  | 0 => simp [sharpVec]
  | 1 => simp [sharpVec]; norm_num
  | 2 => simp [sharpVec]; norm_num
  | 3 => simp [sharpVec]; norm_num
  | 4 => simp [sharpVec]; norm_num
  | 5 => simp [sharpVec]; norm_num
  | 6 => simp [sharpVec]; norm_num
  | m + 7 =>
    have hodd : sharpVec (m + 7) = (-1, 0) := rfl
    rw [hodd]; split_ifs <;> norm_num

/-- Every adjacent cyclic dot product of `signedSharpVec` on an odd ring `n ≥ 7` is at most `-9/10`. -/
theorem signedSharpVec_adj_dot_le {n : ℕ} (hn7 : 7 ≤ n) (hodd : n % 2 = 1) (j : Fin n) :
    let k : ℕ := (j.val + 1) % n
    (signedSharpVec j.val).1 * (signedSharpVec k).1 +
    (signedSharpVec j.val).2 * (signedSharpVec k).2 ≤ -9 / 10 := by
  intro k
  by_cases hwrap : j.val + 1 < n
  · have hk : k = j.val + 1 := Nat.mod_eq_of_lt hwrap
    rw [hk]
    unfold signedSharpVec
    match hj : j.val with
    | 0 => simp [sharpVec]; norm_num
    | 1 => simp [sharpVec]; norm_num
    | 2 => simp [sharpVec]; norm_num
    | 3 => simp [sharpVec]; norm_num
    | 4 => simp [sharpVec]; norm_num
    | 5 => simp [sharpVec]; norm_num
    | 6 => simp [sharpVec]; norm_num
    | m + 7 =>
      have h1 : sharpVec (m + 7) = (-1, 0) := rfl
      have h2 : sharpVec (m + 7 + 1) = (-1, 0) := rfl
      by_cases hm : (m + 7) % 2 = 0
      · have hm1 : (m + 7 + 1) % 2 = 1 := by omega
        simp [hm, hm1, h1, h2]; norm_num
      · have hm1 : (m + 7 + 1) % 2 = 0 := by omega
        simp [hm, hm1, h1, h2]; norm_num
  · have hjlast : j.val = n - 1 := by omega
    have hk0 : k = 0 := by
      dsimp only [k]
      rw [show j.val + 1 = n by omega, Nat.mod_self]
    rw [hk0, hjlast]
    have heven : (n - 1) % 2 = 0 := by omega
    unfold signedSharpVec
    by_cases hn_eq : n = 7
    · subst hn_eq; simp [sharpVec]; norm_num
    · obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 7 := ⟨n - 8, by omega⟩
      rw [hm] at heven ⊢
      have h1 : sharpVec (m + 7) = (-1, 0) := rfl
      have h0 : sharpVec 0 = (1, 0) := rfl
      simp [heven, h1, h0]; norm_num

theorem cyclic_sharp {n : ℕ} (hn7 : 7 ≤ n)
    (F : Fin n → ℝ) (sf : Fin n → SignedFaceVars)
    (hFpos : ∀ i, 0 < F i)
    (hpq : ∀ i, |(sf i).p| + |(sf i).q| < 1)
    (hAp_nn : ∀ i, 0 ≤ (sf i).Ap)
    (hmatch : ∀ i, F i * (sf i).Ap = F (nextFin (by omega : 0 < n) i) * (sf (nextFin (by omega : 0 < n) i)).Am)
    (hQ : ∀ α β, 0 ≤ prismQSide (by omega : 0 < n) F sf α β)
    (θ' : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, F i * (sf i).toFaceVars.J_rho (9 / 10) (θ' i) := by
  have hn : 0 < n := by omega
  let θ : Fin n → ℝ := fun i => signOf (sf i).p * signOf (sf i).q * θ' i
  have hθ_back : ∀ i, signOf (sf i).p * signOf (sf i).q * θ i = θ' i := by
    intro i; dsimp only [θ]
    have h1 : (signOf (sf i).p * signOf (sf i).q) ^ 2 = 1 := by
      rw [mul_pow, signOf_sq, signOf_sq]; norm_num
    calc signOf (sf i).p * signOf (sf i).q * (signOf (sf i).p * signOf (sf i).q * θ' i)
        = (signOf (sf i).p * signOf (sf i).q) ^ 2 * θ' i := by ring
      _ = θ' i := by rw [h1, one_mul]
  let Dsum := ∑ i : Fin n,
    (F i / 2) * (1 + (sf i).p ^ 2 / 3) *
      ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss)
  let Esum := ∑ i : Fin n,
    let j := nextFin hn i
    let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
    let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
    let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
    let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
    (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)
  have hD_nn : 0 ≤ Dsum := prismQSide_diag_avg (by omega) F sf hQ θ
  have hcorr : 0 ≤ Dsum + (-(9 / 10 : ℝ)) * Esum := by
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have htest := hQ (fun i => altSign i.val * s0 (sf i).p) (fun i => altSign i.val * s0 (sf i).p * θ i)
      rw [prismQSide_scaled] at htest
      have h1 : ∀ i : Fin n, altSign i.val ^ 2 = 1 := fun i => altSign_sq i.val
      have h2 : ∀ i : Fin n, altSign i.val * altSign (nextFin hn i).val = -1 := fun i =>
        altSign_adj_mul heven i
      simp_rw [h1, one_mul, h2] at htest
      have hDE : 0 ≤ Dsum - Esum := by
        have hEq : ∑ i : Fin n, (-1 : ℝ) *
            (let j := nextFin hn i
             let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
             let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
             let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
             let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
             (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) = -Esum := by
          rw [← Finset.mul_sum]; ring
        have htest' : 0 ≤ Dsum + (-Esum) := by rwa [hEq] at htest
        linarith
      linarith
    · -- Odd `n ≥ 7`: average the 2-component `signedSharpVec` test over all `n` cyclic shifts!
      let cDot : Fin n → ℝ := fun j =>
        (signedSharpVec j.val).1 * (signedSharpVec ((j.val + 1) % n)).1 +
        (signedSharpVec j.val).2 * (signedSharpVec ((j.val + 1) % n)).2
      have hcDot_le : ∀ j : Fin n, cDot j ≤ -(9 / 10 : ℝ) := fun j => by
        linarith [signedSharpVec_adj_dot_le hn7 hodd j]
      obtain ⟨_, t, ht0, ht1, ht_eq⟩ := exact_cyclic_correlation_weights hn (9 / 10) (by norm_num) cDot hcDot_le
      have hshift_bij : ∀ i : Fin n, Function.Bijective (fun k : Fin n => (⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
        intro i
        refine (Finite.injective_iff_bijective).mp ?_
        intro a b hab
        have hmod : (i.val + a.val) % n = (i.val + b.val) % n := congrArg Fin.val hab
        apply Fin.ext
        by_cases ha : i.val + a.val < n <;> by_cases hb : i.val + b.val < n
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
        · have hb' : i.val + b.val - n < n := by omega
          rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hb'] at hmod; omega
        · have ha' : i.val + a.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb] at hmod; omega
        · have ha' : i.val + a.val - n < n := by omega
          have hb' : i.val + b.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt ha',
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hb'] at hmod; omega
      let u1 : Fin n → Fin n → ℝ := fun k i => (signedSharpVec ((i.val + k.val) % n)).1
      let u2 : Fin n → Fin n → ℝ := fun k i => (signedSharpVec ((i.val + k.val) % n)).2
      have hsum_nn : 0 ≤ ∑ k : Fin n,
          (prismQSide hn F sf (fun i => u1 k i * s0 (sf i).p) (fun i => u1 k i * s0 (sf i).p * θ i) +
           prismQSide hn F sf (fun i => u2 k i * s0 (sf i).p) (fun i => u2 k i * s0 (sf i).p * θ i)) :=
        Finset.sum_nonneg fun k _ => add_nonneg (hQ _ _) (hQ _ _)
      have hsum_eval :
          ∑ k : Fin n,
            (prismQSide hn F sf (fun i => u1 k i * s0 (sf i).p) (fun i => u1 k i * s0 (sf i).p * θ i) +
             prismQSide hn F sf (fun i => u2 k i * s0 (sf i).p) (fun i => u2 k i * s0 (sf i).p * θ i)) =
          (n : ℝ) * (Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum) := by
        simp_rw [prismQSide_scaled]
        have hre : ∀ k : Fin n,
            ((∑ i : Fin n, u1 k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
                ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) +
             (∑ i : Fin n, (u1 k i * u1 k (nextFin hn i)) *
                (let j := nextFin hn i
                 let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                 let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                 let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                 let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                 (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)))) +
            ((∑ i : Fin n, u2 k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
                ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) +
             (∑ i : Fin n, (u2 k i * u2 k (nextFin hn i)) *
                (let j := nextFin hn i
                 let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                 let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                 let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                 let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                 (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)))) =
            Dsum +
            ∑ i : Fin n, cDot ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ *
                (let j := nextFin hn i
                 let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                 let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                 let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                 let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                 (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) := by
          intro k
          have hDpart :
              (∑ i : Fin n, u1 k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
                  ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) +
              (∑ i : Fin n, u2 k i ^ 2 * ((F i / 2) * (1 + (sf i).p ^ 2 / 3) *
                  ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss))) = Dsum := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hnorm := signedSharpVec_norm_sq ((i.val + k.val) % n)
            let term := (F i / 2) * (1 + (sf i).p ^ 2 / 3) *
              ((sf i).Qtt + 2 * θ i * ((sf i).T0 / 6) + θ i ^ 2 * (sf i).Qss)
            change u1 k i ^ 2 * term + u2 k i ^ 2 * term = term
            dsimp only [u1, u2]
            calc (signedSharpVec ((i.val + k.val) % n)).1 ^ 2 * term +
                 (signedSharpVec ((i.val + k.val) % n)).2 ^ 2 * term
                = ((signedSharpVec ((i.val + k.val) % n)).1 ^ 2 +
                   (signedSharpVec ((i.val + k.val) % n)).2 ^ 2) * term := by ring
              _ = 1 * term := by rw [hnorm]
              _ = term := one_mul term
          have hEpart :
              (∑ i : Fin n, (u1 k i * u1 k (nextFin hn i)) *
                  (let j := nextFin hn i
                   let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                   let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                   let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                   let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                   (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3))) +
              (∑ i : Fin n, (u2 k i * u2 k (nextFin hn i)) *
                  (let j := nextFin hn i
                   let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                   let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                   let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                   let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                   (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3))) =
              ∑ i : Fin n, cDot ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ *
                  (let j := nextFin hn i
                   let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
                   let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
                   let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
                   let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
                   (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hmod_next : ((nextFin hn i).val + k.val) % n = ((i.val + k.val) % n + 1) % n := by
              unfold nextFin; dsimp only
              rw [Nat.add_mod ((i.val + 1) % n) k.val, Nat.mod_mod, ← Nat.add_mod,
                  Nat.add_mod ((i.val + k.val) % n) 1, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            dsimp only [u1, u2, cDot]
            rw [hmod_next]; ring
          linarith
        simp_rw [hre, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ i : Fin n,
            ∑ k : Fin n, cDot ⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ *
              (let j := nextFin hn i
               let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
               let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
               let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
               let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
               (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) =
            (∑ j : Fin n, cDot j) *
              (let j := nextFin hn i
               let Bi := s0 (sf i).p * (1 + ((sf i).q + (sf i).p * θ i))
               let Ai := s0 (sf i).p * (-(sf i).p / 3 + (1 - (sf i).q / 3) * θ i)
               let Bj := s0 (sf j).p * (1 - ((sf j).q + (sf j).p * θ j))
               let Aj := s0 (sf j).p * (-(sf j).p / 3 + (-1 - (sf j).q / 3) * θ j)
               (F i * (sf i).Ap / 4) * (Ai * Aj + Bi * Bj / 3)) := by
          intro i
          rw [← Finset.sum_mul]
          congr 1
          exact Fintype.sum_bijective (fun k : Fin n => (⟨(i.val + k.val) % n, Nat.mod_lt _ hn⟩ : Fin n))
            (hshift_bij i) _ _ (fun _ => rfl)
        simp_rw [hinner, ← Finset.mul_sum]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        dsimp only [Esum]
        field_simp [hn_ne]
      rw [hsum_eval] at hsum_nn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hring_nn : 0 ≤ Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum :=
        nonneg_of_mul_nonneg_right hsum_nn hn_pos
      have hmix : 0 ≤ t * (Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum) + (1 - t) * Dsum :=
        add_nonneg (mul_nonneg ht0 hring_nn) (mul_nonneg (by linarith) hD_nn)
      have hcomb : t * (Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum) + (1 - t) * Dsum =
          Dsum + (-(9 / 10 : ℝ)) * Esum := by
        calc t * (Dsum + ((∑ j : Fin n, cDot j) / (n : ℝ)) * Esum) + (1 - t) * Dsum
            = Dsum + (t * ((∑ j : Fin n, cDot j) / (n : ℝ))) * Esum := by ring
          _ = Dsum + (-(9 / 10 : ℝ)) * Esum := by rw [ht_eq]
      linarith
  have hres := cyclic_decouple_from_corr hn (9 / 10) (by norm_num) F sf hFpos hpq hAp_nn hmatch θ hcorr
  simpa only [hθ_back] using hres

theorem StationaryUnitPrism.correlation {n : ℕ} (P : StationaryUnitPrism n)
    (hn : 7 ≤ n) (θ : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, P.F i * (P.normFace i).J_rho (9 / 10) (θ i) :=
  cyclic_sharp hn P.F P.signedFace P.hF_pos P.hpq P.Ap_nonneg P.hEdgeSym P.hQ_psd θ
end
end SteinitzPrism
