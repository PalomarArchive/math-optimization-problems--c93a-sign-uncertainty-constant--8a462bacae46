module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperZone_A_om
import SignUnc.SwarUpperSp_A_0
import SignUnc.SwarUpperSp_A_1
import SignUnc.SwarUpperSp_A_2
import SignUnc.SwarUpperSp_A_3
import SignUnc.SwarUpperSp_A_4
import SignUnc.SwarUpperSp_A_5
import SignUnc.SwarUpperSp_A_6
import SignUnc.SwarUpperSp_A_7
import SignUnc.SwarUpperSp_A_8
import SignUnc.SwarUpperFt_A_4
import SignUnc.SwarUpperFt_A_5
import SUCert.SwarZone_A_30
import SignUnc.SwarUpperZone_A_c14

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma shard_A_30_sp {j t : ℕ} (_hj1 : 7936 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 7936) :
    ∀ i < 15, (laneInt 80 (zone_A_30_bs.getD i (0, 0)).1 (zone_A_30_bs.getD i (0, 0)).2 t : ℝ) = (if i < 5 then (laneInt 80 (sp_A_0_BpFn i) (sp_A_0_BmFn i) (j - 282) : ℝ) else 0) + (if i < 5 then (laneInt 80 (sp_A_1_BpFn i) (sp_A_1_BmFn i) (j - 282) : ℝ) else 0) + (if i < 6 then (laneInt 80 (sp_A_2_BpFn i) (sp_A_2_BmFn i) (j - 282) : ℝ) else 0) + (if i < 6 then (laneInt 80 (sp_A_3_BpFn i) (sp_A_3_BmFn i) (j - 282) : ℝ) else 0) + (if i < 6 then (laneInt 80 (sp_A_4_BpFn i) (sp_A_4_BmFn i) (j - 282) : ℝ) else 0) + (if i < 7 then (laneInt 80 (sp_A_5_BpFn i) (sp_A_5_BmFn i) (j - 282) : ℝ) else 0) + (if i < 7 then (laneInt 80 (sp_A_6_BpFn i) (sp_A_6_BmFn i) (j - 282) : ℝ) else 0) + (if i < 8 then (laneInt 80 (sp_A_7_BpFn i) (sp_A_7_BmFn i) (j - 282) : ℝ) else 0) + (if i < 8 then (laneInt 80 (sp_A_8_BpFn i) (sp_A_8_BmFn i) (j - 282) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 7654 256 sp_A_0_Bp_0, sliceL 80 7654 256 sp_A_0_Bm_0), (sliceL 80 7654 256 sp_A_1_Bp_0, sliceL 80 7654 256 sp_A_1_Bm_0), (sliceL 80 7654 256 sp_A_2_Bp_0, sliceL 80 7654 256 sp_A_2_Bm_0), (sliceL 80 7654 256 sp_A_3_Bp_0, sliceL 80 7654 256 sp_A_3_Bm_0), (sliceL 80 7654 256 sp_A_4_Bp_0, sliceL 80 7654 256 sp_A_4_Bm_0), (sliceL 80 7654 256 sp_A_5_Bp_0, sliceL 80 7654 256 sp_A_5_Bm_0), (sliceL 80 7654 256 sp_A_6_Bp_0, sliceL 80 7654 256 sp_A_6_Bm_0), (sliceL 80 7654 256 sp_A_7_Bp_0, sliceL 80 7654 256 sp_A_7_Bm_0), (sliceL 80 7654 256 sp_A_8_Bp_0, sliceL 80 7654 256 sp_A_8_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_A_30_bs.getD 0 (0, 0)).1 (zone_A_30_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 7654 256 sp_A_0_Bp_0, sliceL 80 7654 256 sp_A_0_Bm_0), (sliceL 80 7654 256 sp_A_1_Bp_0, sliceL 80 7654 256 sp_A_1_Bm_0), (sliceL 80 7654 256 sp_A_2_Bp_0, sliceL 80 7654 256 sp_A_2_Bm_0), (sliceL 80 7654 256 sp_A_3_Bp_0, sliceL 80 7654 256 sp_A_3_Bm_0), (sliceL 80 7654 256 sp_A_4_Bp_0, sliceL 80 7654 256 sp_A_4_Bm_0), (sliceL 80 7654 256 sp_A_5_Bp_0, sliceL 80 7654 256 sp_A_5_Bm_0), (sliceL 80 7654 256 sp_A_6_Bp_0, sliceL 80 7654 256 sp_A_6_Bm_0), (sliceL 80 7654 256 sp_A_7_Bp_0, sliceL 80 7654 256 sp_A_7_Bm_0), (sliceL 80 7654 256 sp_A_8_Bp_0, sliceL 80 7654 256 sp_A_8_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_A_30_bp_0 z_A_30_bm_0 t : ℝ) = _; rw [z_A_30_bp_0_eq, z_A_30_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 7654 256 _ _ t _ht, show 7654 + t = j - 282 by omega, sp_A_0_BpFn, sp_A_0_BmFn, sp_A_1_BpFn, sp_A_1_BmFn, sp_A_2_BpFn, sp_A_2_BmFn, sp_A_3_BpFn, sp_A_3_BmFn, sp_A_4_BpFn, sp_A_4_BmFn, sp_A_5_BpFn, sp_A_5_BmFn, sp_A_6_BpFn, sp_A_6_BmFn, sp_A_7_BpFn, sp_A_7_BmFn, sp_A_8_BpFn, sp_A_8_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 7654 256 sp_A_0_Bp_1, sliceL 80 7654 256 sp_A_0_Bm_1), (sliceL 80 7654 256 sp_A_1_Bp_1, sliceL 80 7654 256 sp_A_1_Bm_1), (sliceL 80 7654 256 sp_A_2_Bp_1, sliceL 80 7654 256 sp_A_2_Bm_1), (sliceL 80 7654 256 sp_A_3_Bp_1, sliceL 80 7654 256 sp_A_3_Bm_1), (sliceL 80 7654 256 sp_A_4_Bp_1, sliceL 80 7654 256 sp_A_4_Bm_1), (sliceL 80 7654 256 sp_A_5_Bp_1, sliceL 80 7654 256 sp_A_5_Bm_1), (sliceL 80 7654 256 sp_A_6_Bp_1, sliceL 80 7654 256 sp_A_6_Bm_1), (sliceL 80 7654 256 sp_A_7_Bp_1, sliceL 80 7654 256 sp_A_7_Bm_1), (sliceL 80 7654 256 sp_A_8_Bp_1, sliceL 80 7654 256 sp_A_8_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_A_30_bs.getD 1 (0, 0)).1 (zone_A_30_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 7654 256 sp_A_0_Bp_1, sliceL 80 7654 256 sp_A_0_Bm_1), (sliceL 80 7654 256 sp_A_1_Bp_1, sliceL 80 7654 256 sp_A_1_Bm_1), (sliceL 80 7654 256 sp_A_2_Bp_1, sliceL 80 7654 256 sp_A_2_Bm_1), (sliceL 80 7654 256 sp_A_3_Bp_1, sliceL 80 7654 256 sp_A_3_Bm_1), (sliceL 80 7654 256 sp_A_4_Bp_1, sliceL 80 7654 256 sp_A_4_Bm_1), (sliceL 80 7654 256 sp_A_5_Bp_1, sliceL 80 7654 256 sp_A_5_Bm_1), (sliceL 80 7654 256 sp_A_6_Bp_1, sliceL 80 7654 256 sp_A_6_Bm_1), (sliceL 80 7654 256 sp_A_7_Bp_1, sliceL 80 7654 256 sp_A_7_Bm_1), (sliceL 80 7654 256 sp_A_8_Bp_1, sliceL 80 7654 256 sp_A_8_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_A_30_bp_1 z_A_30_bm_1 t : ℝ) = _; rw [z_A_30_bp_1_eq, z_A_30_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 7654 256 _ _ t _ht, show 7654 + t = j - 282 by omega, sp_A_0_BpFn, sp_A_0_BmFn, sp_A_1_BpFn, sp_A_1_BmFn, sp_A_2_BpFn, sp_A_2_BmFn, sp_A_3_BpFn, sp_A_3_BmFn, sp_A_4_BpFn, sp_A_4_BmFn, sp_A_5_BpFn, sp_A_5_BmFn, sp_A_6_BpFn, sp_A_6_BmFn, sp_A_7_BpFn, sp_A_7_BmFn, sp_A_8_BpFn, sp_A_8_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 7654 256 sp_A_0_Bp_2, sliceL 80 7654 256 sp_A_0_Bm_2), (sliceL 80 7654 256 sp_A_1_Bp_2, sliceL 80 7654 256 sp_A_1_Bm_2), (sliceL 80 7654 256 sp_A_2_Bp_2, sliceL 80 7654 256 sp_A_2_Bm_2), (sliceL 80 7654 256 sp_A_3_Bp_2, sliceL 80 7654 256 sp_A_3_Bm_2), (sliceL 80 7654 256 sp_A_4_Bp_2, sliceL 80 7654 256 sp_A_4_Bm_2), (sliceL 80 7654 256 sp_A_5_Bp_2, sliceL 80 7654 256 sp_A_5_Bm_2), (sliceL 80 7654 256 sp_A_6_Bp_2, sliceL 80 7654 256 sp_A_6_Bm_2), (sliceL 80 7654 256 sp_A_7_Bp_2, sliceL 80 7654 256 sp_A_7_Bm_2), (sliceL 80 7654 256 sp_A_8_Bp_2, sliceL 80 7654 256 sp_A_8_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_A_30_bs.getD 2 (0, 0)).1 (zone_A_30_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 7654 256 sp_A_0_Bp_2, sliceL 80 7654 256 sp_A_0_Bm_2), (sliceL 80 7654 256 sp_A_1_Bp_2, sliceL 80 7654 256 sp_A_1_Bm_2), (sliceL 80 7654 256 sp_A_2_Bp_2, sliceL 80 7654 256 sp_A_2_Bm_2), (sliceL 80 7654 256 sp_A_3_Bp_2, sliceL 80 7654 256 sp_A_3_Bm_2), (sliceL 80 7654 256 sp_A_4_Bp_2, sliceL 80 7654 256 sp_A_4_Bm_2), (sliceL 80 7654 256 sp_A_5_Bp_2, sliceL 80 7654 256 sp_A_5_Bm_2), (sliceL 80 7654 256 sp_A_6_Bp_2, sliceL 80 7654 256 sp_A_6_Bm_2), (sliceL 80 7654 256 sp_A_7_Bp_2, sliceL 80 7654 256 sp_A_7_Bm_2), (sliceL 80 7654 256 sp_A_8_Bp_2, sliceL 80 7654 256 sp_A_8_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_A_30_bp_2 z_A_30_bm_2 t : ℝ) = _; rw [z_A_30_bp_2_eq, z_A_30_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 7654 256 _ _ t _ht, show 7654 + t = j - 282 by omega, sp_A_0_BpFn, sp_A_0_BmFn, sp_A_1_BpFn, sp_A_1_BmFn, sp_A_2_BpFn, sp_A_2_BmFn, sp_A_3_BpFn, sp_A_3_BmFn, sp_A_4_BpFn, sp_A_4_BmFn, sp_A_5_BpFn, sp_A_5_BmFn, sp_A_6_BpFn, sp_A_6_BmFn, sp_A_7_BpFn, sp_A_7_BmFn, sp_A_8_BpFn, sp_A_8_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 7654 256 sp_A_0_Bp_3, sliceL 80 7654 256 sp_A_0_Bm_3), (sliceL 80 7654 256 sp_A_1_Bp_3, sliceL 80 7654 256 sp_A_1_Bm_3), (sliceL 80 7654 256 sp_A_2_Bp_3, sliceL 80 7654 256 sp_A_2_Bm_3), (sliceL 80 7654 256 sp_A_3_Bp_3, sliceL 80 7654 256 sp_A_3_Bm_3), (sliceL 80 7654 256 sp_A_4_Bp_3, sliceL 80 7654 256 sp_A_4_Bm_3), (sliceL 80 7654 256 sp_A_5_Bp_3, sliceL 80 7654 256 sp_A_5_Bm_3), (sliceL 80 7654 256 sp_A_6_Bp_3, sliceL 80 7654 256 sp_A_6_Bm_3), (sliceL 80 7654 256 sp_A_7_Bp_3, sliceL 80 7654 256 sp_A_7_Bm_3), (sliceL 80 7654 256 sp_A_8_Bp_3, sliceL 80 7654 256 sp_A_8_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_A_30_bs.getD 3 (0, 0)).1 (zone_A_30_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 7654 256 sp_A_0_Bp_3, sliceL 80 7654 256 sp_A_0_Bm_3), (sliceL 80 7654 256 sp_A_1_Bp_3, sliceL 80 7654 256 sp_A_1_Bm_3), (sliceL 80 7654 256 sp_A_2_Bp_3, sliceL 80 7654 256 sp_A_2_Bm_3), (sliceL 80 7654 256 sp_A_3_Bp_3, sliceL 80 7654 256 sp_A_3_Bm_3), (sliceL 80 7654 256 sp_A_4_Bp_3, sliceL 80 7654 256 sp_A_4_Bm_3), (sliceL 80 7654 256 sp_A_5_Bp_3, sliceL 80 7654 256 sp_A_5_Bm_3), (sliceL 80 7654 256 sp_A_6_Bp_3, sliceL 80 7654 256 sp_A_6_Bm_3), (sliceL 80 7654 256 sp_A_7_Bp_3, sliceL 80 7654 256 sp_A_7_Bm_3), (sliceL 80 7654 256 sp_A_8_Bp_3, sliceL 80 7654 256 sp_A_8_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_A_30_bp_3 z_A_30_bm_3 t : ℝ) = _; rw [z_A_30_bp_3_eq, z_A_30_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 7654 256 _ _ t _ht, show 7654 + t = j - 282 by omega, sp_A_0_BpFn, sp_A_0_BmFn, sp_A_1_BpFn, sp_A_1_BmFn, sp_A_2_BpFn, sp_A_2_BmFn, sp_A_3_BpFn, sp_A_3_BmFn, sp_A_4_BpFn, sp_A_4_BmFn, sp_A_5_BpFn, sp_A_5_BmFn, sp_A_6_BpFn, sp_A_6_BmFn, sp_A_7_BpFn, sp_A_7_BmFn, sp_A_8_BpFn, sp_A_8_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 7654 256 sp_A_0_Bp_4, sliceL 80 7654 256 sp_A_0_Bm_4), (sliceL 80 7654 256 sp_A_1_Bp_4, sliceL 80 7654 256 sp_A_1_Bm_4), (sliceL 80 7654 256 sp_A_2_Bp_4, sliceL 80 7654 256 sp_A_2_Bm_4), (sliceL 80 7654 256 sp_A_3_Bp_4, sliceL 80 7654 256 sp_A_3_Bm_4), (sliceL 80 7654 256 sp_A_4_Bp_4, sliceL 80 7654 256 sp_A_4_Bm_4), (sliceL 80 7654 256 sp_A_5_Bp_4, sliceL 80 7654 256 sp_A_5_Bm_4), (sliceL 80 7654 256 sp_A_6_Bp_4, sliceL 80 7654 256 sp_A_6_Bm_4), (sliceL 80 7654 256 sp_A_7_Bp_4, sliceL 80 7654 256 sp_A_7_Bm_4), (sliceL 80 7654 256 sp_A_8_Bp_4, sliceL 80 7654 256 sp_A_8_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_0_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_1_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_A_30_bs.getD 4 (0, 0)).1 (zone_A_30_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 7654 256 sp_A_0_Bp_4, sliceL 80 7654 256 sp_A_0_Bm_4), (sliceL 80 7654 256 sp_A_1_Bp_4, sliceL 80 7654 256 sp_A_1_Bm_4), (sliceL 80 7654 256 sp_A_2_Bp_4, sliceL 80 7654 256 sp_A_2_Bm_4), (sliceL 80 7654 256 sp_A_3_Bp_4, sliceL 80 7654 256 sp_A_3_Bm_4), (sliceL 80 7654 256 sp_A_4_Bp_4, sliceL 80 7654 256 sp_A_4_Bm_4), (sliceL 80 7654 256 sp_A_5_Bp_4, sliceL 80 7654 256 sp_A_5_Bm_4), (sliceL 80 7654 256 sp_A_6_Bp_4, sliceL 80 7654 256 sp_A_6_Bm_4), (sliceL 80 7654 256 sp_A_7_Bp_4, sliceL 80 7654 256 sp_A_7_Bm_4), (sliceL 80 7654 256 sp_A_8_Bp_4, sliceL 80 7654 256 sp_A_8_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_A_30_bp_4 z_A_30_bm_4 t : ℝ) = _; rw [z_A_30_bp_4_eq, z_A_30_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 7654 256 _ _ t _ht, show 7654 + t = j - 282 by omega, sp_A_0_BpFn, sp_A_0_BmFn, sp_A_1_BpFn, sp_A_1_BmFn, sp_A_2_BpFn, sp_A_2_BmFn, sp_A_3_BpFn, sp_A_3_BmFn, sp_A_4_BpFn, sp_A_4_BmFn, sp_A_5_BpFn, sp_A_5_BmFn, sp_A_6_BpFn, sp_A_6_BmFn, sp_A_7_BpFn, sp_A_7_BmFn, sp_A_8_BpFn, sp_A_8_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 7654 256 sp_A_2_Bp_5, sliceL 80 7654 256 sp_A_2_Bm_5), (sliceL 80 7654 256 sp_A_3_Bp_5, sliceL 80 7654 256 sp_A_3_Bm_5), (sliceL 80 7654 256 sp_A_4_Bp_5, sliceL 80 7654 256 sp_A_4_Bm_5), (sliceL 80 7654 256 sp_A_5_Bp_5, sliceL 80 7654 256 sp_A_5_Bm_5), (sliceL 80 7654 256 sp_A_6_Bp_5, sliceL 80 7654 256 sp_A_6_Bm_5), (sliceL 80 7654 256 sp_A_7_Bp_5, sliceL 80 7654 256 sp_A_7_Bm_5), (sliceL 80 7654 256 sp_A_8_Bp_5, sliceL 80 7654 256 sp_A_8_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_A_30_bs.getD 5 (0, 0)).1 (zone_A_30_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 7654 256 sp_A_2_Bp_5, sliceL 80 7654 256 sp_A_2_Bm_5), (sliceL 80 7654 256 sp_A_3_Bp_5, sliceL 80 7654 256 sp_A_3_Bm_5), (sliceL 80 7654 256 sp_A_4_Bp_5, sliceL 80 7654 256 sp_A_4_Bm_5), (sliceL 80 7654 256 sp_A_5_Bp_5, sliceL 80 7654 256 sp_A_5_Bm_5), (sliceL 80 7654 256 sp_A_6_Bp_5, sliceL 80 7654 256 sp_A_6_Bm_5), (sliceL 80 7654 256 sp_A_7_Bp_5, sliceL 80 7654 256 sp_A_7_Bm_5), (sliceL 80 7654 256 sp_A_8_Bp_5, sliceL 80 7654 256 sp_A_8_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_A_30_bp_5 z_A_30_bm_5 t : ℝ) = _; rw [z_A_30_bp_5_eq, z_A_30_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 7654 256 _ _ t _ht, show 7654 + t = j - 282 by omega, sp_A_2_BpFn, sp_A_2_BmFn, sp_A_3_BpFn, sp_A_3_BmFn, sp_A_4_BpFn, sp_A_4_BmFn, sp_A_5_BpFn, sp_A_5_BmFn, sp_A_6_BpFn, sp_A_6_BmFn, sp_A_7_BpFn, sp_A_7_BmFn, sp_A_8_BpFn, sp_A_8_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 7654 256 sp_A_5_Bp_6, sliceL 80 7654 256 sp_A_5_Bm_6), (sliceL 80 7654 256 sp_A_6_Bp_6, sliceL 80 7654 256 sp_A_6_Bm_6), (sliceL 80 7654 256 sp_A_7_Bp_6, sliceL 80 7654 256 sp_A_7_Bm_6), (sliceL 80 7654 256 sp_A_8_Bp_6, sliceL 80 7654 256 sp_A_8_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_6_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_A_30_bs.getD 6 (0, 0)).1 (zone_A_30_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 7654 256 sp_A_5_Bp_6, sliceL 80 7654 256 sp_A_5_Bm_6), (sliceL 80 7654 256 sp_A_6_Bp_6, sliceL 80 7654 256 sp_A_6_Bm_6), (sliceL 80 7654 256 sp_A_7_Bp_6, sliceL 80 7654 256 sp_A_7_Bm_6), (sliceL 80 7654 256 sp_A_8_Bp_6, sliceL 80 7654 256 sp_A_8_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_A_30_bp_6 z_A_30_bm_6 t : ℝ) = _; rw [z_A_30_bp_6_eq, z_A_30_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 7654 256 _ _ t _ht, show 7654 + t = j - 282 by omega, sp_A_5_BpFn, sp_A_5_BmFn, sp_A_6_BpFn, sp_A_6_BmFn, sp_A_7_BpFn, sp_A_7_BmFn, sp_A_8_BpFn, sp_A_8_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 7654 256 sp_A_7_Bp_7, sliceL 80 7654 256 sp_A_7_Bm_7), (sliceL 80 7654 256 sp_A_8_Bp_7, sliceL 80 7654 256 sp_A_8_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_7_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_A_8_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_A_30_bs.getD 7 (0, 0)).1 (zone_A_30_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 7654 256 sp_A_7_Bp_7, sliceL 80 7654 256 sp_A_7_Bm_7), (sliceL 80 7654 256 sp_A_8_Bp_7, sliceL 80 7654 256 sp_A_8_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_A_30_bp_7 z_A_30_bm_7 t : ℝ) = _; rw [z_A_30_bp_7_eq, z_A_30_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 7654 256 _ _ t _ht, show 7654 + t = j - 282 by omega, sp_A_7_BpFn, sp_A_7_BmFn, sp_A_8_BpFn, sp_A_8_BmFn]; norm_num
  | 8 => simp [zone_A_30_bs, laneInt, lane_zero]
  | 9 => simp [zone_A_30_bs, laneInt, lane_zero]
  | 10 => simp [zone_A_30_bs, laneInt, lane_zero]
  | 11 => simp [zone_A_30_bs, laneInt, lane_zero]
  | 12 => simp [zone_A_30_bs, laneInt, lane_zero]
  | 13 => simp [zone_A_30_bs, laneInt, lane_zero]
  | 14 => simp [zone_A_30_bs, laneInt, lane_zero]
  | _ + 15 => omega

private lemma shard_A_30_ft_8 {j t : ℕ} (_hj1 : 7936 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 7936) (u : ℝ) :
    (∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 ([(z_A_30_e8_p_0, z_A_30_e8_m_0), (z_A_30_e8_p_1, z_A_30_e8_m_1), (z_A_30_e8_p_2, z_A_30_e8_m_2), (z_A_30_e8_p_3, z_A_30_e8_m_3)].getD q (0, 0)).1 ([(z_A_30_e8_p_0, z_A_30_e8_m_0), (z_A_30_e8_p_1, z_A_30_e8_m_1), (z_A_30_e8_p_2, z_A_30_e8_m_2), (z_A_30_e8_p_3, z_A_30_e8_m_3)].getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) * (if i - q < 7 then (laneInt 80 ([(z_A_30_t8_p_0, z_A_30_t8_m_0), (z_A_30_t8_p_1, z_A_30_t8_m_1), (z_A_30_t8_p_2, z_A_30_t8_m_2), (z_A_30_t8_p_3, z_A_30_t8_m_3), (z_A_30_t8_p_4, z_A_30_t8_m_4), (z_A_30_t8_p_5, z_A_30_t8_m_5), (z_A_30_t8_p_6, z_A_30_t8_m_6)].getD (i - q) (0, 0)).1 ([(z_A_30_t8_p_0, z_A_30_t8_m_0), (z_A_30_t8_p_1, z_A_30_t8_m_1), (z_A_30_t8_p_2, z_A_30_t8_m_2), (z_A_30_t8_p_3, z_A_30_t8_m_3), (z_A_30_t8_p_4, z_A_30_t8_m_4), (z_A_30_t8_p_5, z_A_30_t8_m_5), (z_A_30_t8_p_6, z_A_30_t8_m_6)].getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i) = ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 (ev_A_8_EpFn q) (ev_A_8_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) * (if i - q < 7 then (laneInt 80 (ft_A_8_TpFn (i - q)) (ft_A_8_TmFn (i - q)) (j % 4096) : ℝ) / 2 ^ 64 else 0)) * u ^ i := by
  have hmod_eq : 3840 + t = j % 4096 := by omega
  have hoff_eq : 7654 + t = j - 282 := by omega
  refine Finset.sum_congr rfl fun i _ => congrArg (· * u ^ i) (Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) ?_ ?_)
  · match q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_A_30_e8_p_0_eq, z_A_30_e8_m_0_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_8_EpFn, ev_A_8_EmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e8_p_1_eq, z_A_30_e8_m_1_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_8_EpFn, ev_A_8_EmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e8_p_2_eq, z_A_30_e8_m_2_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_8_EpFn, ev_A_8_EmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e8_p_3_eq, z_A_30_e8_m_3_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_8_EpFn, ev_A_8_EmFn] | _ + 4 => simp
  · match i - q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_A_30_t8_p_0_eq, z_A_30_t8_m_0_eq, laneInt_sliceL 80 3840 256 _ _ t _ht, hmod_eq, ft_A_8_TpFn, ft_A_8_TmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t8_p_1_eq, z_A_30_t8_m_1_eq, laneInt_sliceL 80 3840 256 _ _ t _ht, hmod_eq, ft_A_8_TpFn, ft_A_8_TmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t8_p_2_eq, z_A_30_t8_m_2_eq, laneInt_sliceL 80 3840 256 _ _ t _ht, hmod_eq, ft_A_8_TpFn, ft_A_8_TmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t8_p_3_eq, z_A_30_t8_m_3_eq, laneInt_sliceL 80 3840 256 _ _ t _ht, hmod_eq, ft_A_8_TpFn, ft_A_8_TmFn] | 4 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t8_p_4_eq, z_A_30_t8_m_4_eq, laneInt_sliceL 80 3840 256 _ _ t _ht, hmod_eq, ft_A_8_TpFn, ft_A_8_TmFn] | 5 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t8_p_5_eq, z_A_30_t8_m_5_eq, laneInt_sliceL 80 3840 256 _ _ t _ht, hmod_eq, ft_A_8_TpFn, ft_A_8_TmFn] | 6 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t8_p_6_eq, z_A_30_t8_m_6_eq, laneInt_sliceL 80 3840 256 _ _ t _ht, hmod_eq, ft_A_8_TpFn, ft_A_8_TmFn] | _ + 7 => simp

private lemma shard_A_30_ft_9 {j t : ℕ} (_hj1 : 7936 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 7936) (u : ℝ) :
    (∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 ([(z_A_30_e9_p_0, z_A_30_e9_m_0), (z_A_30_e9_p_1, z_A_30_e9_m_1), (z_A_30_e9_p_2, z_A_30_e9_m_2), (z_A_30_e9_p_3, z_A_30_e9_m_3)].getD q (0, 0)).1 ([(z_A_30_e9_p_0, z_A_30_e9_m_0), (z_A_30_e9_p_1, z_A_30_e9_m_1), (z_A_30_e9_p_2, z_A_30_e9_m_2), (z_A_30_e9_p_3, z_A_30_e9_m_3)].getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) * (if i - q < 6 then (laneInt 80 ([(z_A_30_t9_p_0, z_A_30_t9_m_0), (z_A_30_t9_p_1, z_A_30_t9_m_1), (z_A_30_t9_p_2, z_A_30_t9_m_2), (z_A_30_t9_p_3, z_A_30_t9_m_3), (z_A_30_t9_p_4, z_A_30_t9_m_4), (z_A_30_t9_p_5, z_A_30_t9_m_5)].getD (i - q) (0, 0)).1 ([(z_A_30_t9_p_0, z_A_30_t9_m_0), (z_A_30_t9_p_1, z_A_30_t9_m_1), (z_A_30_t9_p_2, z_A_30_t9_m_2), (z_A_30_t9_p_3, z_A_30_t9_m_3), (z_A_30_t9_p_4, z_A_30_t9_m_4), (z_A_30_t9_p_5, z_A_30_t9_m_5)].getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i) = ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 (ev_A_9_EpFn q) (ev_A_9_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) * (if i - q < 6 then (laneInt 80 (ft_A_9_TpFn (i - q)) (ft_A_9_TmFn (i - q)) (j % 8192) : ℝ) / 2 ^ 64 else 0)) * u ^ i := by
  have hmod_eq : 7936 + t = j % 8192 := by omega
  have hoff_eq : 7654 + t = j - 282 := by omega
  refine Finset.sum_congr rfl fun i _ => congrArg (· * u ^ i) (Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) ?_ ?_)
  · match q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_A_30_e9_p_0_eq, z_A_30_e9_m_0_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_9_EpFn, ev_A_9_EmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e9_p_1_eq, z_A_30_e9_m_1_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_9_EpFn, ev_A_9_EmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e9_p_2_eq, z_A_30_e9_m_2_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_9_EpFn, ev_A_9_EmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e9_p_3_eq, z_A_30_e9_m_3_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_9_EpFn, ev_A_9_EmFn] | _ + 4 => simp
  · match i - q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_A_30_t9_p_0_eq, z_A_30_t9_m_0_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_9_TpFn, ft_A_9_TmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t9_p_1_eq, z_A_30_t9_m_1_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_9_TpFn, ft_A_9_TmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t9_p_2_eq, z_A_30_t9_m_2_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_9_TpFn, ft_A_9_TmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t9_p_3_eq, z_A_30_t9_m_3_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_9_TpFn, ft_A_9_TmFn] | 4 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t9_p_4_eq, z_A_30_t9_m_4_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_9_TpFn, ft_A_9_TmFn] | 5 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t9_p_5_eq, z_A_30_t9_m_5_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_9_TpFn, ft_A_9_TmFn] | _ + 6 => simp

private lemma shard_A_30_ft_10 {j t : ℕ} (_hj1 : 7936 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 7936) (u : ℝ) :
    (∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 3 then (laneInt 80 ([(z_A_30_e10_p_0, z_A_30_e10_m_0), (z_A_30_e10_p_1, z_A_30_e10_m_1), (z_A_30_e10_p_2, z_A_30_e10_m_2)].getD q (0, 0)).1 ([(z_A_30_e10_p_0, z_A_30_e10_m_0), (z_A_30_e10_p_1, z_A_30_e10_m_1), (z_A_30_e10_p_2, z_A_30_e10_m_2)].getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) * (if i - q < 5 then (laneInt 80 ([(z_A_30_t10_p_0, z_A_30_t10_m_0), (z_A_30_t10_p_1, z_A_30_t10_m_1), (z_A_30_t10_p_2, z_A_30_t10_m_2), (z_A_30_t10_p_3, z_A_30_t10_m_3), (z_A_30_t10_p_4, z_A_30_t10_m_4)].getD (i - q) (0, 0)).1 ([(z_A_30_t10_p_0, z_A_30_t10_m_0), (z_A_30_t10_p_1, z_A_30_t10_m_1), (z_A_30_t10_p_2, z_A_30_t10_m_2), (z_A_30_t10_p_3, z_A_30_t10_m_3), (z_A_30_t10_p_4, z_A_30_t10_m_4)].getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i) = ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 3 then (laneInt 80 (ev_A_10_EpFn q) (ev_A_10_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) * (if i - q < 5 then (laneInt 80 (ft_A_10_TpFn (i - q)) (ft_A_10_TmFn (i - q)) (j % 16384) : ℝ) / 2 ^ 64 else 0)) * u ^ i := by
  have hmod_eq : 7936 + t = j % 16384 := by omega
  have hoff_eq : 7654 + t = j - 282 := by omega
  refine Finset.sum_congr rfl fun i _ => congrArg (· * u ^ i) (Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) ?_ ?_)
  · match q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_A_30_e10_p_0_eq, z_A_30_e10_m_0_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_10_EpFn, ev_A_10_EmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e10_p_1_eq, z_A_30_e10_m_1_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_10_EpFn, ev_A_10_EmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e10_p_2_eq, z_A_30_e10_m_2_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_10_EpFn, ev_A_10_EmFn] | _ + 3 => simp
  · match i - q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_A_30_t10_p_0_eq, z_A_30_t10_m_0_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_10_TpFn, ft_A_10_TmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t10_p_1_eq, z_A_30_t10_m_1_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_10_TpFn, ft_A_10_TmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t10_p_2_eq, z_A_30_t10_m_2_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_10_TpFn, ft_A_10_TmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t10_p_3_eq, z_A_30_t10_m_3_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_10_TpFn, ft_A_10_TmFn] | 4 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t10_p_4_eq, z_A_30_t10_m_4_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_10_TpFn, ft_A_10_TmFn] | _ + 5 => simp

private lemma shard_A_30_ft_11 {j t : ℕ} (_hj1 : 7936 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 7936) (u : ℝ) :
    (∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 3 then (laneInt 80 ([(z_A_30_e11_p_0, z_A_30_e11_m_0), (z_A_30_e11_p_1, z_A_30_e11_m_1), (z_A_30_e11_p_2, z_A_30_e11_m_2)].getD q (0, 0)).1 ([(z_A_30_e11_p_0, z_A_30_e11_m_0), (z_A_30_e11_p_1, z_A_30_e11_m_1), (z_A_30_e11_p_2, z_A_30_e11_m_2)].getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) * (if i - q < 4 then (laneInt 80 ([(z_A_30_t11_p_0, z_A_30_t11_m_0), (z_A_30_t11_p_1, z_A_30_t11_m_1), (z_A_30_t11_p_2, z_A_30_t11_m_2), (z_A_30_t11_p_3, z_A_30_t11_m_3)].getD (i - q) (0, 0)).1 ([(z_A_30_t11_p_0, z_A_30_t11_m_0), (z_A_30_t11_p_1, z_A_30_t11_m_1), (z_A_30_t11_p_2, z_A_30_t11_m_2), (z_A_30_t11_p_3, z_A_30_t11_m_3)].getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i) = ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 3 then (laneInt 80 (ev_A_11_EpFn q) (ev_A_11_EmFn q) (j - 282) : ℝ) / 2 ^ 64 else 0) * (if i - q < 4 then (laneInt 80 (ft_A_11_TpFn (i - q)) (ft_A_11_TmFn (i - q)) (j % 32768) : ℝ) / 2 ^ 64 else 0)) * u ^ i := by
  have hmod_eq : 7936 + t = j % 32768 := by omega
  have hoff_eq : 7654 + t = j - 282 := by omega
  refine Finset.sum_congr rfl fun i _ => congrArg (· * u ^ i) (Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) ?_ ?_)
  · match q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_A_30_e11_p_0_eq, z_A_30_e11_m_0_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_11_EpFn, ev_A_11_EmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e11_p_1_eq, z_A_30_e11_m_1_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_11_EpFn, ev_A_11_EmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_e11_p_2_eq, z_A_30_e11_m_2_eq, laneInt_sliceL 80 7654 256 _ _ t _ht, hoff_eq, ev_A_11_EpFn, ev_A_11_EmFn] | _ + 3 => simp
  · match i - q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_A_30_t11_p_0_eq, z_A_30_t11_m_0_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_11_TpFn, ft_A_11_TmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t11_p_1_eq, z_A_30_t11_m_1_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_11_TpFn, ft_A_11_TmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t11_p_2_eq, z_A_30_t11_m_2_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_11_TpFn, ft_A_11_TmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_A_30_t11_p_3_eq, z_A_30_t11_m_3_eq, laneInt_sliceL 80 7936 256 _ _ t _ht, hmod_eq, ft_A_11_TpFn, ft_A_11_TmFn] | _ + 4 => simp

lemma shard_A_30 : ∀ y : ℝ, (2 * (7936 : ℝ) - 1) / (2 * 512) ≤ y → y ≤ (2 * (8192 : ℝ) - 1) / (2 * 512) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 512) (j0 := 7936) (j1 := 8192) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 7936 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 512 + u / (2 * 512) with hy_def
  have hy_ge : (2 * (7936 : ℝ) - 1) / (2 * 512) ≤ y := by (have hjR : (7936 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 37794958554881904735083556160781 8 256 zone_A_30_bs _ zone_A_30_fs zone_A_30_ok t ht hu
  have hsum_sp := shard_A_30_sp hj1 ht ht_def
  have hlen_bs : zone_A_30_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_A_30_bs.getD i (0, 0)).1 (zone_A_30_bs.getD i (0, 0)).2 t : ℝ)) _ zone_A_30_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_A_30_bs.getD i (0, 0)).1 (zone_A_30_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (4 + 1), (laneInt 80 (sp_A_0_BpFn p) (sp_A_0_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (4 + 1), (laneInt 80 (sp_A_1_BpFn p) (sp_A_1_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (5 + 1), (laneInt 80 (sp_A_2_BpFn p) (sp_A_2_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (5 + 1), (laneInt 80 (sp_A_3_BpFn p) (sp_A_3_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (5 + 1), (laneInt 80 (sp_A_4_BpFn p) (sp_A_4_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (6 + 1), (laneInt 80 (sp_A_5_BpFn p) (sp_A_5_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (6 + 1), (laneInt 80 (sp_A_6_BpFn p) (sp_A_6_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (7 + 1), (laneInt 80 (sp_A_7_BpFn p) (sp_A_7_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (7 + 1), (laneInt 80 (sp_A_8_BpFn p) (sp_A_8_BmFn p) (j - 282) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_A_30_bs.getD i (0, 0)).1 (zone_A_30_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 5 then (laneInt 80 (sp_A_0_BpFn i) (sp_A_0_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 5 then (laneInt 80 (sp_A_1_BpFn i) (sp_A_1_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 6 then (laneInt 80 (sp_A_2_BpFn i) (sp_A_2_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 6 then (laneInt 80 (sp_A_3_BpFn i) (sp_A_3_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 6 then (laneInt 80 (sp_A_4_BpFn i) (sp_A_4_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 7 then (laneInt 80 (sp_A_5_BpFn i) (sp_A_5_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 7 then (laneInt 80 (sp_A_6_BpFn i) (sp_A_6_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 8 then (laneInt 80 (sp_A_7_BpFn i) (sp_A_7_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 8 then (laneInt 80 (sp_A_8_BpFn i) (sp_A_8_BmFn i) (j - 282) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_A (14 + 1) (4 + 1) _ (by omega), sum_range_ite_lt_A (14 + 1) (4 + 1) _ (by omega), sum_range_ite_lt_A (14 + 1) (5 + 1) _ (by omega), sum_range_ite_lt_A (14 + 1) (5 + 1) _ (by omega), sum_range_ite_lt_A (14 + 1) (5 + 1) _ (by omega), sum_range_ite_lt_A (14 + 1) (6 + 1) _ (by omega), sum_range_ite_lt_A (14 + 1) (6 + 1) _ (by omega), sum_range_ite_lt_A (14 + 1) (7 + 1) _ (by omega), sum_range_ite_lt_A (14 + 1) (7 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_A y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
  have hsp0 := sp_A_0_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp0
  have hft0 := ft_post_A_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_A_1_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp1
  have hft1 := ft_post_A_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_A_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_post_A_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_A_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_post_A_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_A_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_post_A_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_A_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_post_A_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_A_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
  have hft6 := ft_post_A_6 (y := y) (by linarith only [hy_ge])
  have hsp7 := sp_A_7_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp7
  have hft7 := ft_post_A_7 (y := y) (by linarith only [hy_ge])
  have hsp8 := sp_A_8_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp8
  have hft8 := ft_A_8_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hft8
  have hsp9 := sp_post_A_9 (y := y) (by linarith only [hy_ge])
  have hft9 := ft_A_9_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hft9
  have hsp10 := sp_post_A_10 (y := y) (by linarith only [hy_ge])
  have hft10 := ft_A_10_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hft10
  have hsp11 := sp_post_A_11 (y := y) (by linarith only [hy_ge])
  have hft11 := ft_A_11_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hft11
  simp only [zone_A_30_fs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hck
  rw [shard_A_30_ft_8 hj1 ht ht_def u] at hck
  rw [shard_A_30_ft_9 hj1 ht ht_def u] at hck
  rw [shard_A_30_ft_10 hj1 ht ht_def u] at hck
  rw [shard_A_30_ft_11 hj1 ht ht_def u] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

end SignUnc.Swar
