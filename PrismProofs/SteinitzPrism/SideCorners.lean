module

public import PrismProofs.SteinitzPrism.CapArea

@[expose] public section

/-! The four cyclic corner determinants on a side are positive, including
at the cyclic wrap. Only the oriented three-plane incidences are used. -/
namespace SteinitzPrism.Mesh.Side
open Basic
noncomputable section
variable {n : ℕ} {P : Planes n}

structure Quad where
  N : Vec3
  a : Vec3
  b : Vec3
  c : Vec3
  d : Vec3

def shape (P : Planes n) (i : Fin n) : Quad :=
  ⟨P.normal (side i), vertex P false (prev i), vertex P false i,
    vertex P true i, vertex P true (prev i)⟩

structure Good (f : Quad) : Prop where
  unit : dot3 f.N f.N = 1
  pa : dot3 f.N f.a = 1
  pb : dot3 f.N f.b = 1
  pc : dot3 f.N f.c = 1
  pd : dot3 f.N f.d = 1
  abc : 0 < det3 f.N (f.b - f.a) (f.c - f.a)
  bcd : 0 < det3 f.N (f.c - f.b) (f.d - f.b)
  cda : 0 < det3 f.N (f.d - f.c) (f.a - f.c)
  dab : 0 < det3 f.N (f.a - f.d) (f.b - f.d)

theorem cyclic (a b c : Vec3) : det3 a b c = det3 b c a := by
  unfold det3 dot3 cross3
  ring

theorem swap (a b c : Vec3) : det3 a b c = -det3 b a c := by
  unfold det3 dot3 cross3
  ring

theorem corner {N a b c u v : Vec3} {l k : ℝ} (hn : dot3 N N = 1)
    (ha : dot3 N a = 1) (hb : dot3 N b = 1) (hc : dot3 N c = 1)
    (ho : 0 < det3 N u v) (hua : dot3 u a = l) (hub : dot3 u b = l)
    (huc : dot3 u c < l) (hva : dot3 v a < k) (hvb : dot3 v b = k)
    (hvc : dot3 v c = k) : 0 < det3 N (b - a) (c - a) := by
  have he := Cap.identity N u v (b-a) (c-a) hn (by rw [dot_sub,hb,ha,sub_self])
    (by rw [dot_sub,hc,ha,sub_self])
  rw [dot_sub,dot_sub,dot_sub,dot_sub,hua,hub,hvb,hvc,sub_self,zero_mul,zero_sub] at he
  apply pos_of_mul_pos_right _ ho.le
  rw [he]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr huc) (sub_pos.mpr hva))

theorem other (h : OpenPrism P) (s : Bool) (i : Fin n) :
    dot3 (P.normal (side i)) (vertex P s (prev i)) = P.level (side i) := by
  have ha := (on_three h s (prev i)).2.2
  rwa [next_prev] at ha

theorem before (h : OpenPrism P) (s : Bool) (i : Fin n) :
    dot3 (P.normal (side (prev i))) (vertex P s i) < P.level (side (prev i)) := by
  have ha := forward h s (prev i)
  rwa [next_prev] at ha

theorem good (h : OpenPrism P) (ht : Tangent P) (i : Fin n) : Good (shape P i) := by
  have ha := (other h false i).trans (ht _)
  have hb := (on_three h false i).2.1.trans (ht _)
  have hc := (on_three h true i).2.1.trans (ht _)
  have hd := (other h true i).trans (ht _)
  have hn := h.unit (side i)
  have hm (j : Fin n) : 0 < -det3 (P.normal (cap false)) (P.normal (side j))
      (P.normal (side (succ j))) := by simpa using h.orient false j
  have hp (j : Fin n) : 0 < det3 (P.normal (cap true)) (P.normal (side j))
      (P.normal (side (succ j))) := by simpa using h.orient true j
  refine ⟨hn,ha,hb,hc,hd,?_,?_,?_,?_⟩
  · exact corner hn ha hb hc (by rw [swap]; exact hm i) (on_three h false (prev i)).1
      (on_three h false i).1 (opposite h true i) (backward h false i)
      (on_three h false i).2.2 (on_three h true i).2.2
  · exact corner hn hb hc hd (by rw [← cyclic]; exact hp i) (on_three h false i).2.2
      (on_three h true i).2.2 (backward h true i) (opposite h false i)
      (on_three h true i).1 (on_three h true (prev i)).1
  · exact corner hn hc hd ha (by rw [cyclic]; have he := hp (prev i); rw [next_prev] at he; exact he)
      (on_three h true i).1 (on_three h true (prev i)).1 (opposite h false (prev i))
      (before h true i) (on_three h true (prev i)).2.1 (on_three h false (prev i)).2.1
  · exact corner hn hd ha hb (by rw [swap,← cyclic]; have he := hm (prev i); rw [next_prev] at he; exact he)
      (on_three h true (prev i)).2.1 (on_three h false (prev i)).2.1 (before h false i)
      (opposite h true (prev i)) (on_three h false (prev i)).1 (on_three h false i).1

end
end SteinitzPrism.Mesh.Side
