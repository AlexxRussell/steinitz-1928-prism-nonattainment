module

public import PrismProofs.SteinitzPrism.LimitData
public import PrismProofs.SteinitzPrism.LimitScale

@[expose] public section

namespace SteinitzPrism.Mesh.Closure
noncomputable section
open Filter Topology
variable {n : ℕ} {p q : ℕ → Planes n}

def Approaches (p : ℕ → Planes n) : Prop :=
  (∀ k, OpenPrism (p k)) ∧ Tendsto (fun k => quotient (p k)) atTop (𝓝 (sInf (values n)))

theorem minimizing_exists (hn : 6 ≤ n) : ∃ p : ℕ → Planes n, Approaches p := by
  obtain ⟨u,_,hu,hq⟩ := exists_seq_tendsto_sInf (values_nonempty hn) (values_bdd n)
  change ∀ k, ∃ Q : Planes n, OpenPrism Q ∧ quotient Q = u k at hq
  choose p hp he using hq
  exact ⟨p,hp,by simpa only [he] using hu⟩

theorem normalized_approaches (hp : Approaches p) (hc : ∀ k, UnitCopy (p k) (q k)) :
    Approaches q :=
  ⟨fun k => (hc k).open_prism,by simp only [fun k => (hc k).ratio]; exact hp.2⟩

theorem Approaches.subseq (hp : Approaches p) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Approaches (p ∘ φ) :=
  ⟨fun k => hp.1 (φ k),hp.2.comp hφ.tendsto_atTop⟩

theorem quotient_bound {P : Planes n} (h : OpenPrism P) (hv : volume P = 1) :
    surface P ≤ quotient P + 1 := by
  rw [quotient,hv,one_pow,div_one]
  by_cases hs : surface P ≤ 1
  · exact le_add_of_nonneg_of_le (pow_nonneg h.surface_pos.le _) hs
  · have hs1 : 1 ≤ surface P := le_of_not_ge hs
    have hc : 1 ≤ surface P ^ 2 := one_le_pow₀ hs1
    nlinarith only [hc,mul_le_mul_of_nonneg_left hc h.surface_pos.le]

theorem subsequence (hp : Approaches p) :
    ∃ (q : ℕ → Planes n) (d : Trace n) (φ : ℕ → ℕ), (∀ k, UnitCopy (p k) (q k)) ∧
      StrictMono φ ∧ Tendsto (fun k => data (q (φ k))) atTop (𝓝 d) := by
  choose q hq using fun k => unit_copy (hp.1 k)
  let A := sInf (values n) + 2
  have he : ∀ᶠ k in atTop, surface (q k) ≤ A := by
    have h := (normalized_approaches hp hq).2
    filter_upwards [h.eventually (gt_mem_nhds (lt_add_one (sInf (values n))))] with k hk
    have h1 := quotient_bound (hq k).open_prism (hq k).unitVol
    change quotient (q k) < sInf (values n) + 1 at hk
    unfold A
    linarith only [h1,hk]
  let S := Metric.closedBall (0 : Trace n) (1 + 3*bound n A)
  have hm : ∀ᶠ k in atTop, data (q k) ∈ S := by
    filter_upwards [he] with k hk
    rw [Metric.mem_closedBall,dist_zero_right]
    exact data_bound (hq k).open_prism (hq k).center (hq k).unitVol hk
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨d,_,φ,hφ,hd⟩ := hS.tendsto_subseq' hm.frequently
  exact ⟨q,d,φ,hq,hφ,hd⟩

end
end SteinitzPrism.Mesh.Closure
