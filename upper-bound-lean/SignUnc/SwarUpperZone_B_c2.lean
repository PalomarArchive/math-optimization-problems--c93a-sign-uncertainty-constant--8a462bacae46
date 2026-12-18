module

public import SignUnc.SwarUpperBase
import SignUnc.SwarUpperZone_B_om
import SignUnc.SwarUpperSp_B_0
import SignUnc.SwarUpperSp_B_1
import SignUnc.SwarUpperSp_B_2
import SignUnc.SwarUpperSp_B_3
import SignUnc.SwarUpperSp_B_4
import SignUnc.SwarUpperSp_B_5
import SignUnc.SwarUpperSp_B_6
import SignUnc.SwarUpperSp_B_7
import SignUnc.SwarUpperFt_B_0
import SUCert.SwarZone_B_8
import SUCert.SwarZone_B_9
import SUCert.SwarZone_B_10
import SUCert.SwarZone_B_11
import SignUnc.SwarUpperZone_A_c3

@[expose] public section

namespace SignUnc.Swar

open Finset BigOperators Real SignUnc SignUnc.Chk Ival.Ball

private lemma shard_B_8_sp {j t : ℕ} (_hj1 : 3072 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 3072) :
    ∀ i < 15, (laneInt 80 (zone_B_8_bs.getD i (0, 0)).1 (zone_B_8_bs.getD i (0, 0)).2 t : ℝ) = (if i < 7 then (laneInt 80 (sp_B_0_BpFn i) (sp_B_0_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 8 then (laneInt 80 (sp_B_1_BpFn i) (sp_B_1_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 9 then (laneInt 80 (sp_B_2_BpFn i) (sp_B_2_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 9 then (laneInt 80 (sp_B_3_BpFn i) (sp_B_3_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 10 then (laneInt 80 (sp_B_4_BpFn i) (sp_B_4_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_B_5_BpFn i) (sp_B_5_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_B_6_BpFn i) (sp_B_6_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 14 then (laneInt 80 (sp_B_7_BpFn i) (sp_B_7_BmFn i) (j - 1024) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_0_Bp_0, sliceL 80 2048 256 sp_B_0_Bm_0), (sliceL 80 2048 256 sp_B_1_Bp_0, sliceL 80 2048 256 sp_B_1_Bm_0), (sliceL 80 2048 256 sp_B_2_Bp_0, sliceL 80 2048 256 sp_B_2_Bm_0), (sliceL 80 2048 256 sp_B_3_Bp_0, sliceL 80 2048 256 sp_B_3_Bm_0), (sliceL 80 2048 256 sp_B_4_Bp_0, sliceL 80 2048 256 sp_B_4_Bm_0), (sliceL 80 2048 256 sp_B_5_Bp_0, sliceL 80 2048 256 sp_B_5_Bm_0), (sliceL 80 2048 256 sp_B_6_Bp_0, sliceL 80 2048 256 sp_B_6_Bm_0), (sliceL 80 2048 256 sp_B_7_Bp_0, sliceL 80 2048 256 sp_B_7_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 0 (0, 0)).1 (zone_B_8_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_0_Bp_0, sliceL 80 2048 256 sp_B_0_Bm_0), (sliceL 80 2048 256 sp_B_1_Bp_0, sliceL 80 2048 256 sp_B_1_Bm_0), (sliceL 80 2048 256 sp_B_2_Bp_0, sliceL 80 2048 256 sp_B_2_Bm_0), (sliceL 80 2048 256 sp_B_3_Bp_0, sliceL 80 2048 256 sp_B_3_Bm_0), (sliceL 80 2048 256 sp_B_4_Bp_0, sliceL 80 2048 256 sp_B_4_Bm_0), (sliceL 80 2048 256 sp_B_5_Bp_0, sliceL 80 2048 256 sp_B_5_Bm_0), (sliceL 80 2048 256 sp_B_6_Bp_0, sliceL 80 2048 256 sp_B_6_Bm_0), (sliceL 80 2048 256 sp_B_7_Bp_0, sliceL 80 2048 256 sp_B_7_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_0 z_B_8_bm_0 t : ℝ) = _; rw [z_B_8_bp_0_eq, z_B_8_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_0_Bp_1, sliceL 80 2048 256 sp_B_0_Bm_1), (sliceL 80 2048 256 sp_B_1_Bp_1, sliceL 80 2048 256 sp_B_1_Bm_1), (sliceL 80 2048 256 sp_B_2_Bp_1, sliceL 80 2048 256 sp_B_2_Bm_1), (sliceL 80 2048 256 sp_B_3_Bp_1, sliceL 80 2048 256 sp_B_3_Bm_1), (sliceL 80 2048 256 sp_B_4_Bp_1, sliceL 80 2048 256 sp_B_4_Bm_1), (sliceL 80 2048 256 sp_B_5_Bp_1, sliceL 80 2048 256 sp_B_5_Bm_1), (sliceL 80 2048 256 sp_B_6_Bp_1, sliceL 80 2048 256 sp_B_6_Bm_1), (sliceL 80 2048 256 sp_B_7_Bp_1, sliceL 80 2048 256 sp_B_7_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 1 (0, 0)).1 (zone_B_8_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_0_Bp_1, sliceL 80 2048 256 sp_B_0_Bm_1), (sliceL 80 2048 256 sp_B_1_Bp_1, sliceL 80 2048 256 sp_B_1_Bm_1), (sliceL 80 2048 256 sp_B_2_Bp_1, sliceL 80 2048 256 sp_B_2_Bm_1), (sliceL 80 2048 256 sp_B_3_Bp_1, sliceL 80 2048 256 sp_B_3_Bm_1), (sliceL 80 2048 256 sp_B_4_Bp_1, sliceL 80 2048 256 sp_B_4_Bm_1), (sliceL 80 2048 256 sp_B_5_Bp_1, sliceL 80 2048 256 sp_B_5_Bm_1), (sliceL 80 2048 256 sp_B_6_Bp_1, sliceL 80 2048 256 sp_B_6_Bm_1), (sliceL 80 2048 256 sp_B_7_Bp_1, sliceL 80 2048 256 sp_B_7_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_1 z_B_8_bm_1 t : ℝ) = _; rw [z_B_8_bp_1_eq, z_B_8_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_0_Bp_2, sliceL 80 2048 256 sp_B_0_Bm_2), (sliceL 80 2048 256 sp_B_1_Bp_2, sliceL 80 2048 256 sp_B_1_Bm_2), (sliceL 80 2048 256 sp_B_2_Bp_2, sliceL 80 2048 256 sp_B_2_Bm_2), (sliceL 80 2048 256 sp_B_3_Bp_2, sliceL 80 2048 256 sp_B_3_Bm_2), (sliceL 80 2048 256 sp_B_4_Bp_2, sliceL 80 2048 256 sp_B_4_Bm_2), (sliceL 80 2048 256 sp_B_5_Bp_2, sliceL 80 2048 256 sp_B_5_Bm_2), (sliceL 80 2048 256 sp_B_6_Bp_2, sliceL 80 2048 256 sp_B_6_Bm_2), (sliceL 80 2048 256 sp_B_7_Bp_2, sliceL 80 2048 256 sp_B_7_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 2 (0, 0)).1 (zone_B_8_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_0_Bp_2, sliceL 80 2048 256 sp_B_0_Bm_2), (sliceL 80 2048 256 sp_B_1_Bp_2, sliceL 80 2048 256 sp_B_1_Bm_2), (sliceL 80 2048 256 sp_B_2_Bp_2, sliceL 80 2048 256 sp_B_2_Bm_2), (sliceL 80 2048 256 sp_B_3_Bp_2, sliceL 80 2048 256 sp_B_3_Bm_2), (sliceL 80 2048 256 sp_B_4_Bp_2, sliceL 80 2048 256 sp_B_4_Bm_2), (sliceL 80 2048 256 sp_B_5_Bp_2, sliceL 80 2048 256 sp_B_5_Bm_2), (sliceL 80 2048 256 sp_B_6_Bp_2, sliceL 80 2048 256 sp_B_6_Bm_2), (sliceL 80 2048 256 sp_B_7_Bp_2, sliceL 80 2048 256 sp_B_7_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_2 z_B_8_bm_2 t : ℝ) = _; rw [z_B_8_bp_2_eq, z_B_8_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_0_Bp_3, sliceL 80 2048 256 sp_B_0_Bm_3), (sliceL 80 2048 256 sp_B_1_Bp_3, sliceL 80 2048 256 sp_B_1_Bm_3), (sliceL 80 2048 256 sp_B_2_Bp_3, sliceL 80 2048 256 sp_B_2_Bm_3), (sliceL 80 2048 256 sp_B_3_Bp_3, sliceL 80 2048 256 sp_B_3_Bm_3), (sliceL 80 2048 256 sp_B_4_Bp_3, sliceL 80 2048 256 sp_B_4_Bm_3), (sliceL 80 2048 256 sp_B_5_Bp_3, sliceL 80 2048 256 sp_B_5_Bm_3), (sliceL 80 2048 256 sp_B_6_Bp_3, sliceL 80 2048 256 sp_B_6_Bm_3), (sliceL 80 2048 256 sp_B_7_Bp_3, sliceL 80 2048 256 sp_B_7_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 3 (0, 0)).1 (zone_B_8_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_0_Bp_3, sliceL 80 2048 256 sp_B_0_Bm_3), (sliceL 80 2048 256 sp_B_1_Bp_3, sliceL 80 2048 256 sp_B_1_Bm_3), (sliceL 80 2048 256 sp_B_2_Bp_3, sliceL 80 2048 256 sp_B_2_Bm_3), (sliceL 80 2048 256 sp_B_3_Bp_3, sliceL 80 2048 256 sp_B_3_Bm_3), (sliceL 80 2048 256 sp_B_4_Bp_3, sliceL 80 2048 256 sp_B_4_Bm_3), (sliceL 80 2048 256 sp_B_5_Bp_3, sliceL 80 2048 256 sp_B_5_Bm_3), (sliceL 80 2048 256 sp_B_6_Bp_3, sliceL 80 2048 256 sp_B_6_Bm_3), (sliceL 80 2048 256 sp_B_7_Bp_3, sliceL 80 2048 256 sp_B_7_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_3 z_B_8_bm_3 t : ℝ) = _; rw [z_B_8_bp_3_eq, z_B_8_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_0_Bp_4, sliceL 80 2048 256 sp_B_0_Bm_4), (sliceL 80 2048 256 sp_B_1_Bp_4, sliceL 80 2048 256 sp_B_1_Bm_4), (sliceL 80 2048 256 sp_B_2_Bp_4, sliceL 80 2048 256 sp_B_2_Bm_4), (sliceL 80 2048 256 sp_B_3_Bp_4, sliceL 80 2048 256 sp_B_3_Bm_4), (sliceL 80 2048 256 sp_B_4_Bp_4, sliceL 80 2048 256 sp_B_4_Bm_4), (sliceL 80 2048 256 sp_B_5_Bp_4, sliceL 80 2048 256 sp_B_5_Bm_4), (sliceL 80 2048 256 sp_B_6_Bp_4, sliceL 80 2048 256 sp_B_6_Bm_4), (sliceL 80 2048 256 sp_B_7_Bp_4, sliceL 80 2048 256 sp_B_7_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 4 (0, 0)).1 (zone_B_8_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_0_Bp_4, sliceL 80 2048 256 sp_B_0_Bm_4), (sliceL 80 2048 256 sp_B_1_Bp_4, sliceL 80 2048 256 sp_B_1_Bm_4), (sliceL 80 2048 256 sp_B_2_Bp_4, sliceL 80 2048 256 sp_B_2_Bm_4), (sliceL 80 2048 256 sp_B_3_Bp_4, sliceL 80 2048 256 sp_B_3_Bm_4), (sliceL 80 2048 256 sp_B_4_Bp_4, sliceL 80 2048 256 sp_B_4_Bm_4), (sliceL 80 2048 256 sp_B_5_Bp_4, sliceL 80 2048 256 sp_B_5_Bm_4), (sliceL 80 2048 256 sp_B_6_Bp_4, sliceL 80 2048 256 sp_B_6_Bm_4), (sliceL 80 2048 256 sp_B_7_Bp_4, sliceL 80 2048 256 sp_B_7_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_4 z_B_8_bm_4 t : ℝ) = _; rw [z_B_8_bp_4_eq, z_B_8_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_0_Bp_5, sliceL 80 2048 256 sp_B_0_Bm_5), (sliceL 80 2048 256 sp_B_1_Bp_5, sliceL 80 2048 256 sp_B_1_Bm_5), (sliceL 80 2048 256 sp_B_2_Bp_5, sliceL 80 2048 256 sp_B_2_Bm_5), (sliceL 80 2048 256 sp_B_3_Bp_5, sliceL 80 2048 256 sp_B_3_Bm_5), (sliceL 80 2048 256 sp_B_4_Bp_5, sliceL 80 2048 256 sp_B_4_Bm_5), (sliceL 80 2048 256 sp_B_5_Bp_5, sliceL 80 2048 256 sp_B_5_Bm_5), (sliceL 80 2048 256 sp_B_6_Bp_5, sliceL 80 2048 256 sp_B_6_Bm_5), (sliceL 80 2048 256 sp_B_7_Bp_5, sliceL 80 2048 256 sp_B_7_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 5 (0, 0)).1 (zone_B_8_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_0_Bp_5, sliceL 80 2048 256 sp_B_0_Bm_5), (sliceL 80 2048 256 sp_B_1_Bp_5, sliceL 80 2048 256 sp_B_1_Bm_5), (sliceL 80 2048 256 sp_B_2_Bp_5, sliceL 80 2048 256 sp_B_2_Bm_5), (sliceL 80 2048 256 sp_B_3_Bp_5, sliceL 80 2048 256 sp_B_3_Bm_5), (sliceL 80 2048 256 sp_B_4_Bp_5, sliceL 80 2048 256 sp_B_4_Bm_5), (sliceL 80 2048 256 sp_B_5_Bp_5, sliceL 80 2048 256 sp_B_5_Bm_5), (sliceL 80 2048 256 sp_B_6_Bp_5, sliceL 80 2048 256 sp_B_6_Bm_5), (sliceL 80 2048 256 sp_B_7_Bp_5, sliceL 80 2048 256 sp_B_7_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_5 z_B_8_bm_5 t : ℝ) = _; rw [z_B_8_bp_5_eq, z_B_8_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_0_Bp_6, sliceL 80 2048 256 sp_B_0_Bm_6), (sliceL 80 2048 256 sp_B_1_Bp_6, sliceL 80 2048 256 sp_B_1_Bm_6), (sliceL 80 2048 256 sp_B_2_Bp_6, sliceL 80 2048 256 sp_B_2_Bm_6), (sliceL 80 2048 256 sp_B_3_Bp_6, sliceL 80 2048 256 sp_B_3_Bm_6), (sliceL 80 2048 256 sp_B_4_Bp_6, sliceL 80 2048 256 sp_B_4_Bm_6), (sliceL 80 2048 256 sp_B_5_Bp_6, sliceL 80 2048 256 sp_B_5_Bm_6), (sliceL 80 2048 256 sp_B_6_Bp_6, sliceL 80 2048 256 sp_B_6_Bm_6), (sliceL 80 2048 256 sp_B_7_Bp_6, sliceL 80 2048 256 sp_B_7_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 6 (0, 0)).1 (zone_B_8_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_0_Bp_6, sliceL 80 2048 256 sp_B_0_Bm_6), (sliceL 80 2048 256 sp_B_1_Bp_6, sliceL 80 2048 256 sp_B_1_Bm_6), (sliceL 80 2048 256 sp_B_2_Bp_6, sliceL 80 2048 256 sp_B_2_Bm_6), (sliceL 80 2048 256 sp_B_3_Bp_6, sliceL 80 2048 256 sp_B_3_Bm_6), (sliceL 80 2048 256 sp_B_4_Bp_6, sliceL 80 2048 256 sp_B_4_Bm_6), (sliceL 80 2048 256 sp_B_5_Bp_6, sliceL 80 2048 256 sp_B_5_Bm_6), (sliceL 80 2048 256 sp_B_6_Bp_6, sliceL 80 2048 256 sp_B_6_Bm_6), (sliceL 80 2048 256 sp_B_7_Bp_6, sliceL 80 2048 256 sp_B_7_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_6 z_B_8_bm_6 t : ℝ) = _; rw [z_B_8_bp_6_eq, z_B_8_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_1_Bp_7, sliceL 80 2048 256 sp_B_1_Bm_7), (sliceL 80 2048 256 sp_B_2_Bp_7, sliceL 80 2048 256 sp_B_2_Bm_7), (sliceL 80 2048 256 sp_B_3_Bp_7, sliceL 80 2048 256 sp_B_3_Bm_7), (sliceL 80 2048 256 sp_B_4_Bp_7, sliceL 80 2048 256 sp_B_4_Bm_7), (sliceL 80 2048 256 sp_B_5_Bp_7, sliceL 80 2048 256 sp_B_5_Bm_7), (sliceL 80 2048 256 sp_B_6_Bp_7, sliceL 80 2048 256 sp_B_6_Bm_7), (sliceL 80 2048 256 sp_B_7_Bp_7, sliceL 80 2048 256 sp_B_7_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 7 (0, 0)).1 (zone_B_8_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_1_Bp_7, sliceL 80 2048 256 sp_B_1_Bm_7), (sliceL 80 2048 256 sp_B_2_Bp_7, sliceL 80 2048 256 sp_B_2_Bm_7), (sliceL 80 2048 256 sp_B_3_Bp_7, sliceL 80 2048 256 sp_B_3_Bm_7), (sliceL 80 2048 256 sp_B_4_Bp_7, sliceL 80 2048 256 sp_B_4_Bm_7), (sliceL 80 2048 256 sp_B_5_Bp_7, sliceL 80 2048 256 sp_B_5_Bm_7), (sliceL 80 2048 256 sp_B_6_Bp_7, sliceL 80 2048 256 sp_B_6_Bm_7), (sliceL 80 2048 256 sp_B_7_Bp_7, sliceL 80 2048 256 sp_B_7_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_7 z_B_8_bm_7 t : ℝ) = _; rw [z_B_8_bp_7_eq, z_B_8_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_2_Bp_8, sliceL 80 2048 256 sp_B_2_Bm_8), (sliceL 80 2048 256 sp_B_3_Bp_8, sliceL 80 2048 256 sp_B_3_Bm_8), (sliceL 80 2048 256 sp_B_4_Bp_8, sliceL 80 2048 256 sp_B_4_Bm_8), (sliceL 80 2048 256 sp_B_5_Bp_8, sliceL 80 2048 256 sp_B_5_Bm_8), (sliceL 80 2048 256 sp_B_6_Bp_8, sliceL 80 2048 256 sp_B_6_Bm_8), (sliceL 80 2048 256 sp_B_7_Bp_8, sliceL 80 2048 256 sp_B_7_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 8 (0, 0)).1 (zone_B_8_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_2_Bp_8, sliceL 80 2048 256 sp_B_2_Bm_8), (sliceL 80 2048 256 sp_B_3_Bp_8, sliceL 80 2048 256 sp_B_3_Bm_8), (sliceL 80 2048 256 sp_B_4_Bp_8, sliceL 80 2048 256 sp_B_4_Bm_8), (sliceL 80 2048 256 sp_B_5_Bp_8, sliceL 80 2048 256 sp_B_5_Bm_8), (sliceL 80 2048 256 sp_B_6_Bp_8, sliceL 80 2048 256 sp_B_6_Bm_8), (sliceL 80 2048 256 sp_B_7_Bp_8, sliceL 80 2048 256 sp_B_7_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_8 z_B_8_bm_8 t : ℝ) = _; rw [z_B_8_bp_8_eq, z_B_8_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_4_Bp_9, sliceL 80 2048 256 sp_B_4_Bm_9), (sliceL 80 2048 256 sp_B_5_Bp_9, sliceL 80 2048 256 sp_B_5_Bm_9), (sliceL 80 2048 256 sp_B_6_Bp_9, sliceL 80 2048 256 sp_B_6_Bm_9), (sliceL 80 2048 256 sp_B_7_Bp_9, sliceL 80 2048 256 sp_B_7_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 9 (0, 0)).1 (zone_B_8_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_4_Bp_9, sliceL 80 2048 256 sp_B_4_Bm_9), (sliceL 80 2048 256 sp_B_5_Bp_9, sliceL 80 2048 256 sp_B_5_Bm_9), (sliceL 80 2048 256 sp_B_6_Bp_9, sliceL 80 2048 256 sp_B_6_Bm_9), (sliceL 80 2048 256 sp_B_7_Bp_9, sliceL 80 2048 256 sp_B_7_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_9 z_B_8_bm_9 t : ℝ) = _; rw [z_B_8_bp_9_eq, z_B_8_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_5_Bp_10, sliceL 80 2048 256 sp_B_5_Bm_10), (sliceL 80 2048 256 sp_B_6_Bp_10, sliceL 80 2048 256 sp_B_6_Bm_10), (sliceL 80 2048 256 sp_B_7_Bp_10, sliceL 80 2048 256 sp_B_7_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 10 (0, 0)).1 (zone_B_8_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_5_Bp_10, sliceL 80 2048 256 sp_B_5_Bm_10), (sliceL 80 2048 256 sp_B_6_Bp_10, sliceL 80 2048 256 sp_B_6_Bm_10), (sliceL 80 2048 256 sp_B_7_Bp_10, sliceL 80 2048 256 sp_B_7_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_10 z_B_8_bm_10 t : ℝ) = _; rw [z_B_8_bp_10_eq, z_B_8_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_5_Bp_11, sliceL 80 2048 256 sp_B_5_Bm_11), (sliceL 80 2048 256 sp_B_6_Bp_11, sliceL 80 2048 256 sp_B_6_Bm_11), (sliceL 80 2048 256 sp_B_7_Bp_11, sliceL 80 2048 256 sp_B_7_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 11 (0, 0)).1 (zone_B_8_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_5_Bp_11, sliceL 80 2048 256 sp_B_5_Bm_11), (sliceL 80 2048 256 sp_B_6_Bp_11, sliceL 80 2048 256 sp_B_6_Bm_11), (sliceL 80 2048 256 sp_B_7_Bp_11, sliceL 80 2048 256 sp_B_7_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_11 z_B_8_bm_11 t : ℝ) = _; rw [z_B_8_bp_11_eq, z_B_8_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_6_Bp_12, sliceL 80 2048 256 sp_B_6_Bm_12), (sliceL 80 2048 256 sp_B_7_Bp_12, sliceL 80 2048 256 sp_B_7_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 12 (0, 0)).1 (zone_B_8_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_6_Bp_12, sliceL 80 2048 256 sp_B_6_Bm_12), (sliceL 80 2048 256 sp_B_7_Bp_12, sliceL 80 2048 256 sp_B_7_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_12 z_B_8_bm_12 t : ℝ) = _; rw [z_B_8_bp_12_eq, z_B_8_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2048 256 sp_B_7_Bp_13, sliceL 80 2048 256 sp_B_7_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_8_bs.getD 13 (0, 0)).1 (zone_B_8_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 2048 256 sp_B_7_Bp_13, sliceL 80 2048 256 sp_B_7_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_8_bp_13 z_B_8_bm_13 t : ℝ) = _; rw [z_B_8_bp_13_eq, z_B_8_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, laneInt_sliceL 80 2048 256 _ _ t _ht, show 2048 + t = j - 1024 by omega, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num
  | 14 => simp [zone_B_8_bs, laneInt, lane_zero]
  | _ + 15 => omega

private lemma shard_B_8_ft_11 {j t : ℕ} (_hj1 : 3072 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 3072) (u : ℝ) :
    (∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 ([(z_B_8_e11_p_0, z_B_8_e11_m_0), (z_B_8_e11_p_1, z_B_8_e11_m_1), (z_B_8_e11_p_2, z_B_8_e11_m_2), (z_B_8_e11_p_3, z_B_8_e11_m_3)].getD q (0, 0)).1 ([(z_B_8_e11_p_0, z_B_8_e11_m_0), (z_B_8_e11_p_1, z_B_8_e11_m_1), (z_B_8_e11_p_2, z_B_8_e11_m_2), (z_B_8_e11_p_3, z_B_8_e11_m_3)].getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) * (if i - q < 6 then (laneInt 80 ([(z_B_8_t11_p_0, z_B_8_t11_m_0), (z_B_8_t11_p_1, z_B_8_t11_m_1), (z_B_8_t11_p_2, z_B_8_t11_m_2), (z_B_8_t11_p_3, z_B_8_t11_m_3), (z_B_8_t11_p_4, z_B_8_t11_m_4), (z_B_8_t11_p_5, z_B_8_t11_m_5)].getD (i - q) (0, 0)).1 ([(z_B_8_t11_p_0, z_B_8_t11_m_0), (z_B_8_t11_p_1, z_B_8_t11_m_1), (z_B_8_t11_p_2, z_B_8_t11_m_2), (z_B_8_t11_p_3, z_B_8_t11_m_3), (z_B_8_t11_p_4, z_B_8_t11_m_4), (z_B_8_t11_p_5, z_B_8_t11_m_5)].getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i) = ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 (ev_B_11_EpFn q) (ev_B_11_EmFn q) (j - 1024) : ℝ) / 2 ^ 64 else 0) * (if i - q < 6 then (laneInt 80 (ft_B_11_TpFn (i - q)) (ft_B_11_TmFn (i - q)) (j % 4096) : ℝ) / 2 ^ 64 else 0)) * u ^ i := by
  have hmod_eq : 3072 + t = j % 4096 := by omega
  have hoff_eq : 2048 + t = j - 1024 := by omega
  refine Finset.sum_congr rfl fun i _ => congrArg (· * u ^ i) (Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) ?_ ?_)
  · match q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_B_8_e11_p_0_eq, z_B_8_e11_m_0_eq, laneInt_sliceL 80 2048 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_8_e11_p_1_eq, z_B_8_e11_m_1_eq, laneInt_sliceL 80 2048 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_8_e11_p_2_eq, z_B_8_e11_m_2_eq, laneInt_sliceL 80 2048 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_8_e11_p_3_eq, z_B_8_e11_m_3_eq, laneInt_sliceL 80 2048 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | _ + 4 => simp
  · match i - q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_B_8_t11_p_0_eq, z_B_8_t11_m_0_eq, laneInt_sliceL 80 3072 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_8_t11_p_1_eq, z_B_8_t11_m_1_eq, laneInt_sliceL 80 3072 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_8_t11_p_2_eq, z_B_8_t11_m_2_eq, laneInt_sliceL 80 3072 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_8_t11_p_3_eq, z_B_8_t11_m_3_eq, laneInt_sliceL 80 3072 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 4 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_8_t11_p_4_eq, z_B_8_t11_m_4_eq, laneInt_sliceL 80 3072 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 5 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_8_t11_p_5_eq, z_B_8_t11_m_5_eq, laneInt_sliceL 80 3072 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | _ + 6 => simp

lemma shard_B_8 : ∀ y : ℝ, (2 * (3072 : ℝ) - 1) / (2 * 64) ≤ y → y ≤ (2 * (3328 : ℝ) - 1) / (2 * 64) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 64) (j0 := 3072) (j1 := 3328) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 3072 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 64 + u / (2 * 64) with hy_def
  have hy_ge : (2 * (3072 : ℝ) - 1) / (2 * 64) ≤ y := by (have hjR : (3072 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3152309713175103095218989430851 8 256 zone_B_8_bs _ zone_B_8_fs zone_B_8_ok t ht hu
  have hsum_sp := shard_B_8_sp hj1 ht ht_def
  have hlen_bs : zone_B_8_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_B_8_bs.getD i (0, 0)).1 (zone_B_8_bs.getD i (0, 0)).2 t : ℝ)) _ zone_B_8_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_B_8_bs.getD i (0, 0)).1 (zone_B_8_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (6 + 1), (laneInt 80 (sp_B_0_BpFn p) (sp_B_0_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (7 + 1), (laneInt 80 (sp_B_1_BpFn p) (sp_B_1_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (8 + 1), (laneInt 80 (sp_B_2_BpFn p) (sp_B_2_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (8 + 1), (laneInt 80 (sp_B_3_BpFn p) (sp_B_3_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (9 + 1), (laneInt 80 (sp_B_4_BpFn p) (sp_B_4_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_B_5_BpFn p) (sp_B_5_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_B_6_BpFn p) (sp_B_6_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (13 + 1), (laneInt 80 (sp_B_7_BpFn p) (sp_B_7_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_B_8_bs.getD i (0, 0)).1 (zone_B_8_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 7 then (laneInt 80 (sp_B_0_BpFn i) (sp_B_0_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 8 then (laneInt 80 (sp_B_1_BpFn i) (sp_B_1_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 9 then (laneInt 80 (sp_B_2_BpFn i) (sp_B_2_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 9 then (laneInt 80 (sp_B_3_BpFn i) (sp_B_3_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 10 then (laneInt 80 (sp_B_4_BpFn i) (sp_B_4_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_B_5_BpFn i) (sp_B_5_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_B_6_BpFn i) (sp_B_6_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 14 then (laneInt 80 (sp_B_7_BpFn i) (sp_B_7_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_B (14 + 1) (6 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (7 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (13 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_B y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
  have hsp0 := sp_B_0_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp0
  have hft0 := ft_om_B_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_B_1_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp1
  have hft1 := ft_om_B_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_B_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_om_B_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_B_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_om_B_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_B_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_om_B_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_B_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_om_B_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_B_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
  have hft6 := ft_om_B_6 (y := y) (by linarith only [hy_ge])
  have hsp7 := sp_B_7_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp7
  have hft7 := ft_om_B_7 (y := y) (by linarith only [hy_ge])
  have hsp8 := sp_post_B_8 (y := y) (by linarith only [hy_ge])
  have hft8 := ft_post_B_8 (y := y) (by linarith only [hy_ge])
  have hsp9 := sp_om_B_9 (y := y) (by linarith only [hy_ge])
  have hft9 := ft_post_B_9 (y := y) (by linarith only [hy_ge])
  have hsp10 := sp_om_B_10 (y := y) (by linarith only [hy_ge])
  have hft10 := ft_post_B_10 (y := y) (by linarith only [hy_ge])
  have hsp11 := sp_om_B_11 (y := y) (by linarith only [hy_ge])
  have hft11 := ft_B_11_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hft11
  simp only [zone_B_8_fs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hck
  rw [shard_B_8_ft_11 hj1 ht ht_def u] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_B_9_sp {j t : ℕ} (_hj1 : 3328 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 3328) :
    ∀ i < 15, (laneInt 80 (zone_B_9_bs.getD i (0, 0)).1 (zone_B_9_bs.getD i (0, 0)).2 t : ℝ) = (if i < 7 then (laneInt 80 (sp_B_0_BpFn i) (sp_B_0_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 8 then (laneInt 80 (sp_B_1_BpFn i) (sp_B_1_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 9 then (laneInt 80 (sp_B_2_BpFn i) (sp_B_2_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 9 then (laneInt 80 (sp_B_3_BpFn i) (sp_B_3_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 10 then (laneInt 80 (sp_B_4_BpFn i) (sp_B_4_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_B_5_BpFn i) (sp_B_5_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_B_6_BpFn i) (sp_B_6_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 14 then (laneInt 80 (sp_B_7_BpFn i) (sp_B_7_BmFn i) (j - 1024) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_0_Bp_0, sliceL 80 2304 256 sp_B_0_Bm_0), (sliceL 80 2304 256 sp_B_1_Bp_0, sliceL 80 2304 256 sp_B_1_Bm_0), (sliceL 80 2304 256 sp_B_2_Bp_0, sliceL 80 2304 256 sp_B_2_Bm_0), (sliceL 80 2304 256 sp_B_3_Bp_0, sliceL 80 2304 256 sp_B_3_Bm_0), (sliceL 80 2304 256 sp_B_4_Bp_0, sliceL 80 2304 256 sp_B_4_Bm_0), (sliceL 80 2304 256 sp_B_5_Bp_0, sliceL 80 2304 256 sp_B_5_Bm_0), (sliceL 80 2304 256 sp_B_6_Bp_0, sliceL 80 2304 256 sp_B_6_Bm_0), (sliceL 80 2304 256 sp_B_7_Bp_0, sliceL 80 2304 256 sp_B_7_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 0 (0, 0)).1 (zone_B_9_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_0_Bp_0, sliceL 80 2304 256 sp_B_0_Bm_0), (sliceL 80 2304 256 sp_B_1_Bp_0, sliceL 80 2304 256 sp_B_1_Bm_0), (sliceL 80 2304 256 sp_B_2_Bp_0, sliceL 80 2304 256 sp_B_2_Bm_0), (sliceL 80 2304 256 sp_B_3_Bp_0, sliceL 80 2304 256 sp_B_3_Bm_0), (sliceL 80 2304 256 sp_B_4_Bp_0, sliceL 80 2304 256 sp_B_4_Bm_0), (sliceL 80 2304 256 sp_B_5_Bp_0, sliceL 80 2304 256 sp_B_5_Bm_0), (sliceL 80 2304 256 sp_B_6_Bp_0, sliceL 80 2304 256 sp_B_6_Bm_0), (sliceL 80 2304 256 sp_B_7_Bp_0, sliceL 80 2304 256 sp_B_7_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_0 z_B_9_bm_0 t : ℝ) = _; rw [z_B_9_bp_0_eq, z_B_9_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_0_Bp_1, sliceL 80 2304 256 sp_B_0_Bm_1), (sliceL 80 2304 256 sp_B_1_Bp_1, sliceL 80 2304 256 sp_B_1_Bm_1), (sliceL 80 2304 256 sp_B_2_Bp_1, sliceL 80 2304 256 sp_B_2_Bm_1), (sliceL 80 2304 256 sp_B_3_Bp_1, sliceL 80 2304 256 sp_B_3_Bm_1), (sliceL 80 2304 256 sp_B_4_Bp_1, sliceL 80 2304 256 sp_B_4_Bm_1), (sliceL 80 2304 256 sp_B_5_Bp_1, sliceL 80 2304 256 sp_B_5_Bm_1), (sliceL 80 2304 256 sp_B_6_Bp_1, sliceL 80 2304 256 sp_B_6_Bm_1), (sliceL 80 2304 256 sp_B_7_Bp_1, sliceL 80 2304 256 sp_B_7_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 1 (0, 0)).1 (zone_B_9_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_0_Bp_1, sliceL 80 2304 256 sp_B_0_Bm_1), (sliceL 80 2304 256 sp_B_1_Bp_1, sliceL 80 2304 256 sp_B_1_Bm_1), (sliceL 80 2304 256 sp_B_2_Bp_1, sliceL 80 2304 256 sp_B_2_Bm_1), (sliceL 80 2304 256 sp_B_3_Bp_1, sliceL 80 2304 256 sp_B_3_Bm_1), (sliceL 80 2304 256 sp_B_4_Bp_1, sliceL 80 2304 256 sp_B_4_Bm_1), (sliceL 80 2304 256 sp_B_5_Bp_1, sliceL 80 2304 256 sp_B_5_Bm_1), (sliceL 80 2304 256 sp_B_6_Bp_1, sliceL 80 2304 256 sp_B_6_Bm_1), (sliceL 80 2304 256 sp_B_7_Bp_1, sliceL 80 2304 256 sp_B_7_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_1 z_B_9_bm_1 t : ℝ) = _; rw [z_B_9_bp_1_eq, z_B_9_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_0_Bp_2, sliceL 80 2304 256 sp_B_0_Bm_2), (sliceL 80 2304 256 sp_B_1_Bp_2, sliceL 80 2304 256 sp_B_1_Bm_2), (sliceL 80 2304 256 sp_B_2_Bp_2, sliceL 80 2304 256 sp_B_2_Bm_2), (sliceL 80 2304 256 sp_B_3_Bp_2, sliceL 80 2304 256 sp_B_3_Bm_2), (sliceL 80 2304 256 sp_B_4_Bp_2, sliceL 80 2304 256 sp_B_4_Bm_2), (sliceL 80 2304 256 sp_B_5_Bp_2, sliceL 80 2304 256 sp_B_5_Bm_2), (sliceL 80 2304 256 sp_B_6_Bp_2, sliceL 80 2304 256 sp_B_6_Bm_2), (sliceL 80 2304 256 sp_B_7_Bp_2, sliceL 80 2304 256 sp_B_7_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 2 (0, 0)).1 (zone_B_9_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_0_Bp_2, sliceL 80 2304 256 sp_B_0_Bm_2), (sliceL 80 2304 256 sp_B_1_Bp_2, sliceL 80 2304 256 sp_B_1_Bm_2), (sliceL 80 2304 256 sp_B_2_Bp_2, sliceL 80 2304 256 sp_B_2_Bm_2), (sliceL 80 2304 256 sp_B_3_Bp_2, sliceL 80 2304 256 sp_B_3_Bm_2), (sliceL 80 2304 256 sp_B_4_Bp_2, sliceL 80 2304 256 sp_B_4_Bm_2), (sliceL 80 2304 256 sp_B_5_Bp_2, sliceL 80 2304 256 sp_B_5_Bm_2), (sliceL 80 2304 256 sp_B_6_Bp_2, sliceL 80 2304 256 sp_B_6_Bm_2), (sliceL 80 2304 256 sp_B_7_Bp_2, sliceL 80 2304 256 sp_B_7_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_2 z_B_9_bm_2 t : ℝ) = _; rw [z_B_9_bp_2_eq, z_B_9_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_0_Bp_3, sliceL 80 2304 256 sp_B_0_Bm_3), (sliceL 80 2304 256 sp_B_1_Bp_3, sliceL 80 2304 256 sp_B_1_Bm_3), (sliceL 80 2304 256 sp_B_2_Bp_3, sliceL 80 2304 256 sp_B_2_Bm_3), (sliceL 80 2304 256 sp_B_3_Bp_3, sliceL 80 2304 256 sp_B_3_Bm_3), (sliceL 80 2304 256 sp_B_4_Bp_3, sliceL 80 2304 256 sp_B_4_Bm_3), (sliceL 80 2304 256 sp_B_5_Bp_3, sliceL 80 2304 256 sp_B_5_Bm_3), (sliceL 80 2304 256 sp_B_6_Bp_3, sliceL 80 2304 256 sp_B_6_Bm_3), (sliceL 80 2304 256 sp_B_7_Bp_3, sliceL 80 2304 256 sp_B_7_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 3 (0, 0)).1 (zone_B_9_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_0_Bp_3, sliceL 80 2304 256 sp_B_0_Bm_3), (sliceL 80 2304 256 sp_B_1_Bp_3, sliceL 80 2304 256 sp_B_1_Bm_3), (sliceL 80 2304 256 sp_B_2_Bp_3, sliceL 80 2304 256 sp_B_2_Bm_3), (sliceL 80 2304 256 sp_B_3_Bp_3, sliceL 80 2304 256 sp_B_3_Bm_3), (sliceL 80 2304 256 sp_B_4_Bp_3, sliceL 80 2304 256 sp_B_4_Bm_3), (sliceL 80 2304 256 sp_B_5_Bp_3, sliceL 80 2304 256 sp_B_5_Bm_3), (sliceL 80 2304 256 sp_B_6_Bp_3, sliceL 80 2304 256 sp_B_6_Bm_3), (sliceL 80 2304 256 sp_B_7_Bp_3, sliceL 80 2304 256 sp_B_7_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_3 z_B_9_bm_3 t : ℝ) = _; rw [z_B_9_bp_3_eq, z_B_9_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_0_Bp_4, sliceL 80 2304 256 sp_B_0_Bm_4), (sliceL 80 2304 256 sp_B_1_Bp_4, sliceL 80 2304 256 sp_B_1_Bm_4), (sliceL 80 2304 256 sp_B_2_Bp_4, sliceL 80 2304 256 sp_B_2_Bm_4), (sliceL 80 2304 256 sp_B_3_Bp_4, sliceL 80 2304 256 sp_B_3_Bm_4), (sliceL 80 2304 256 sp_B_4_Bp_4, sliceL 80 2304 256 sp_B_4_Bm_4), (sliceL 80 2304 256 sp_B_5_Bp_4, sliceL 80 2304 256 sp_B_5_Bm_4), (sliceL 80 2304 256 sp_B_6_Bp_4, sliceL 80 2304 256 sp_B_6_Bm_4), (sliceL 80 2304 256 sp_B_7_Bp_4, sliceL 80 2304 256 sp_B_7_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 4 (0, 0)).1 (zone_B_9_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_0_Bp_4, sliceL 80 2304 256 sp_B_0_Bm_4), (sliceL 80 2304 256 sp_B_1_Bp_4, sliceL 80 2304 256 sp_B_1_Bm_4), (sliceL 80 2304 256 sp_B_2_Bp_4, sliceL 80 2304 256 sp_B_2_Bm_4), (sliceL 80 2304 256 sp_B_3_Bp_4, sliceL 80 2304 256 sp_B_3_Bm_4), (sliceL 80 2304 256 sp_B_4_Bp_4, sliceL 80 2304 256 sp_B_4_Bm_4), (sliceL 80 2304 256 sp_B_5_Bp_4, sliceL 80 2304 256 sp_B_5_Bm_4), (sliceL 80 2304 256 sp_B_6_Bp_4, sliceL 80 2304 256 sp_B_6_Bm_4), (sliceL 80 2304 256 sp_B_7_Bp_4, sliceL 80 2304 256 sp_B_7_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_4 z_B_9_bm_4 t : ℝ) = _; rw [z_B_9_bp_4_eq, z_B_9_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_0_Bp_5, sliceL 80 2304 256 sp_B_0_Bm_5), (sliceL 80 2304 256 sp_B_1_Bp_5, sliceL 80 2304 256 sp_B_1_Bm_5), (sliceL 80 2304 256 sp_B_2_Bp_5, sliceL 80 2304 256 sp_B_2_Bm_5), (sliceL 80 2304 256 sp_B_3_Bp_5, sliceL 80 2304 256 sp_B_3_Bm_5), (sliceL 80 2304 256 sp_B_4_Bp_5, sliceL 80 2304 256 sp_B_4_Bm_5), (sliceL 80 2304 256 sp_B_5_Bp_5, sliceL 80 2304 256 sp_B_5_Bm_5), (sliceL 80 2304 256 sp_B_6_Bp_5, sliceL 80 2304 256 sp_B_6_Bm_5), (sliceL 80 2304 256 sp_B_7_Bp_5, sliceL 80 2304 256 sp_B_7_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 5 (0, 0)).1 (zone_B_9_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_0_Bp_5, sliceL 80 2304 256 sp_B_0_Bm_5), (sliceL 80 2304 256 sp_B_1_Bp_5, sliceL 80 2304 256 sp_B_1_Bm_5), (sliceL 80 2304 256 sp_B_2_Bp_5, sliceL 80 2304 256 sp_B_2_Bm_5), (sliceL 80 2304 256 sp_B_3_Bp_5, sliceL 80 2304 256 sp_B_3_Bm_5), (sliceL 80 2304 256 sp_B_4_Bp_5, sliceL 80 2304 256 sp_B_4_Bm_5), (sliceL 80 2304 256 sp_B_5_Bp_5, sliceL 80 2304 256 sp_B_5_Bm_5), (sliceL 80 2304 256 sp_B_6_Bp_5, sliceL 80 2304 256 sp_B_6_Bm_5), (sliceL 80 2304 256 sp_B_7_Bp_5, sliceL 80 2304 256 sp_B_7_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_5 z_B_9_bm_5 t : ℝ) = _; rw [z_B_9_bp_5_eq, z_B_9_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_0_Bp_6, sliceL 80 2304 256 sp_B_0_Bm_6), (sliceL 80 2304 256 sp_B_1_Bp_6, sliceL 80 2304 256 sp_B_1_Bm_6), (sliceL 80 2304 256 sp_B_2_Bp_6, sliceL 80 2304 256 sp_B_2_Bm_6), (sliceL 80 2304 256 sp_B_3_Bp_6, sliceL 80 2304 256 sp_B_3_Bm_6), (sliceL 80 2304 256 sp_B_4_Bp_6, sliceL 80 2304 256 sp_B_4_Bm_6), (sliceL 80 2304 256 sp_B_5_Bp_6, sliceL 80 2304 256 sp_B_5_Bm_6), (sliceL 80 2304 256 sp_B_6_Bp_6, sliceL 80 2304 256 sp_B_6_Bm_6), (sliceL 80 2304 256 sp_B_7_Bp_6, sliceL 80 2304 256 sp_B_7_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_0_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 6 (0, 0)).1 (zone_B_9_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_0_Bp_6, sliceL 80 2304 256 sp_B_0_Bm_6), (sliceL 80 2304 256 sp_B_1_Bp_6, sliceL 80 2304 256 sp_B_1_Bm_6), (sliceL 80 2304 256 sp_B_2_Bp_6, sliceL 80 2304 256 sp_B_2_Bm_6), (sliceL 80 2304 256 sp_B_3_Bp_6, sliceL 80 2304 256 sp_B_3_Bm_6), (sliceL 80 2304 256 sp_B_4_Bp_6, sliceL 80 2304 256 sp_B_4_Bm_6), (sliceL 80 2304 256 sp_B_5_Bp_6, sliceL 80 2304 256 sp_B_5_Bm_6), (sliceL 80 2304 256 sp_B_6_Bp_6, sliceL 80 2304 256 sp_B_6_Bm_6), (sliceL 80 2304 256 sp_B_7_Bp_6, sliceL 80 2304 256 sp_B_7_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_6 z_B_9_bm_6 t : ℝ) = _; rw [z_B_9_bp_6_eq, z_B_9_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_0_BpFn, sp_B_0_BmFn, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_1_Bp_7, sliceL 80 2304 256 sp_B_1_Bm_7), (sliceL 80 2304 256 sp_B_2_Bp_7, sliceL 80 2304 256 sp_B_2_Bm_7), (sliceL 80 2304 256 sp_B_3_Bp_7, sliceL 80 2304 256 sp_B_3_Bm_7), (sliceL 80 2304 256 sp_B_4_Bp_7, sliceL 80 2304 256 sp_B_4_Bm_7), (sliceL 80 2304 256 sp_B_5_Bp_7, sliceL 80 2304 256 sp_B_5_Bm_7), (sliceL 80 2304 256 sp_B_6_Bp_7, sliceL 80 2304 256 sp_B_6_Bm_7), (sliceL 80 2304 256 sp_B_7_Bp_7, sliceL 80 2304 256 sp_B_7_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 7 (0, 0)).1 (zone_B_9_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_1_Bp_7, sliceL 80 2304 256 sp_B_1_Bm_7), (sliceL 80 2304 256 sp_B_2_Bp_7, sliceL 80 2304 256 sp_B_2_Bm_7), (sliceL 80 2304 256 sp_B_3_Bp_7, sliceL 80 2304 256 sp_B_3_Bm_7), (sliceL 80 2304 256 sp_B_4_Bp_7, sliceL 80 2304 256 sp_B_4_Bm_7), (sliceL 80 2304 256 sp_B_5_Bp_7, sliceL 80 2304 256 sp_B_5_Bm_7), (sliceL 80 2304 256 sp_B_6_Bp_7, sliceL 80 2304 256 sp_B_6_Bm_7), (sliceL 80 2304 256 sp_B_7_Bp_7, sliceL 80 2304 256 sp_B_7_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_7 z_B_9_bm_7 t : ℝ) = _; rw [z_B_9_bp_7_eq, z_B_9_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_2_Bp_8, sliceL 80 2304 256 sp_B_2_Bm_8), (sliceL 80 2304 256 sp_B_3_Bp_8, sliceL 80 2304 256 sp_B_3_Bm_8), (sliceL 80 2304 256 sp_B_4_Bp_8, sliceL 80 2304 256 sp_B_4_Bm_8), (sliceL 80 2304 256 sp_B_5_Bp_8, sliceL 80 2304 256 sp_B_5_Bm_8), (sliceL 80 2304 256 sp_B_6_Bp_8, sliceL 80 2304 256 sp_B_6_Bm_8), (sliceL 80 2304 256 sp_B_7_Bp_8, sliceL 80 2304 256 sp_B_7_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 8 (0, 0)).1 (zone_B_9_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_2_Bp_8, sliceL 80 2304 256 sp_B_2_Bm_8), (sliceL 80 2304 256 sp_B_3_Bp_8, sliceL 80 2304 256 sp_B_3_Bm_8), (sliceL 80 2304 256 sp_B_4_Bp_8, sliceL 80 2304 256 sp_B_4_Bm_8), (sliceL 80 2304 256 sp_B_5_Bp_8, sliceL 80 2304 256 sp_B_5_Bm_8), (sliceL 80 2304 256 sp_B_6_Bp_8, sliceL 80 2304 256 sp_B_6_Bm_8), (sliceL 80 2304 256 sp_B_7_Bp_8, sliceL 80 2304 256 sp_B_7_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_8 z_B_9_bm_8 t : ℝ) = _; rw [z_B_9_bp_8_eq, z_B_9_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_4_Bp_9, sliceL 80 2304 256 sp_B_4_Bm_9), (sliceL 80 2304 256 sp_B_5_Bp_9, sliceL 80 2304 256 sp_B_5_Bm_9), (sliceL 80 2304 256 sp_B_6_Bp_9, sliceL 80 2304 256 sp_B_6_Bm_9), (sliceL 80 2304 256 sp_B_7_Bp_9, sliceL 80 2304 256 sp_B_7_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 9 (0, 0)).1 (zone_B_9_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_4_Bp_9, sliceL 80 2304 256 sp_B_4_Bm_9), (sliceL 80 2304 256 sp_B_5_Bp_9, sliceL 80 2304 256 sp_B_5_Bm_9), (sliceL 80 2304 256 sp_B_6_Bp_9, sliceL 80 2304 256 sp_B_6_Bm_9), (sliceL 80 2304 256 sp_B_7_Bp_9, sliceL 80 2304 256 sp_B_7_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_9 z_B_9_bm_9 t : ℝ) = _; rw [z_B_9_bp_9_eq, z_B_9_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_5_Bp_10, sliceL 80 2304 256 sp_B_5_Bm_10), (sliceL 80 2304 256 sp_B_6_Bp_10, sliceL 80 2304 256 sp_B_6_Bm_10), (sliceL 80 2304 256 sp_B_7_Bp_10, sliceL 80 2304 256 sp_B_7_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 10 (0, 0)).1 (zone_B_9_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_5_Bp_10, sliceL 80 2304 256 sp_B_5_Bm_10), (sliceL 80 2304 256 sp_B_6_Bp_10, sliceL 80 2304 256 sp_B_6_Bm_10), (sliceL 80 2304 256 sp_B_7_Bp_10, sliceL 80 2304 256 sp_B_7_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_10 z_B_9_bm_10 t : ℝ) = _; rw [z_B_9_bp_10_eq, z_B_9_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_5_Bp_11, sliceL 80 2304 256 sp_B_5_Bm_11), (sliceL 80 2304 256 sp_B_6_Bp_11, sliceL 80 2304 256 sp_B_6_Bm_11), (sliceL 80 2304 256 sp_B_7_Bp_11, sliceL 80 2304 256 sp_B_7_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 11 (0, 0)).1 (zone_B_9_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_5_Bp_11, sliceL 80 2304 256 sp_B_5_Bm_11), (sliceL 80 2304 256 sp_B_6_Bp_11, sliceL 80 2304 256 sp_B_6_Bm_11), (sliceL 80 2304 256 sp_B_7_Bp_11, sliceL 80 2304 256 sp_B_7_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_11 z_B_9_bm_11 t : ℝ) = _; rw [z_B_9_bp_11_eq, z_B_9_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_6_Bp_12, sliceL 80 2304 256 sp_B_6_Bm_12), (sliceL 80 2304 256 sp_B_7_Bp_12, sliceL 80 2304 256 sp_B_7_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 12 (0, 0)).1 (zone_B_9_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_6_Bp_12, sliceL 80 2304 256 sp_B_6_Bm_12), (sliceL 80 2304 256 sp_B_7_Bp_12, sliceL 80 2304 256 sp_B_7_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_12 z_B_9_bm_12 t : ℝ) = _; rw [z_B_9_bp_12_eq, z_B_9_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2304 256 sp_B_7_Bp_13, sliceL 80 2304 256 sp_B_7_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_9_bs.getD 13 (0, 0)).1 (zone_B_9_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 2304 256 sp_B_7_Bp_13, sliceL 80 2304 256 sp_B_7_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_9_bp_13 z_B_9_bm_13 t : ℝ) = _; rw [z_B_9_bp_13_eq, z_B_9_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, laneInt_sliceL 80 2304 256 _ _ t _ht, show 2304 + t = j - 1024 by omega, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num
  | 14 => simp [zone_B_9_bs, laneInt, lane_zero]
  | _ + 15 => omega

private lemma shard_B_9_ft_11 {j t : ℕ} (_hj1 : 3328 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 3328) (u : ℝ) :
    (∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 ([(z_B_9_e11_p_0, z_B_9_e11_m_0), (z_B_9_e11_p_1, z_B_9_e11_m_1), (z_B_9_e11_p_2, z_B_9_e11_m_2), (z_B_9_e11_p_3, z_B_9_e11_m_3)].getD q (0, 0)).1 ([(z_B_9_e11_p_0, z_B_9_e11_m_0), (z_B_9_e11_p_1, z_B_9_e11_m_1), (z_B_9_e11_p_2, z_B_9_e11_m_2), (z_B_9_e11_p_3, z_B_9_e11_m_3)].getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) * (if i - q < 6 then (laneInt 80 ([(z_B_9_t11_p_0, z_B_9_t11_m_0), (z_B_9_t11_p_1, z_B_9_t11_m_1), (z_B_9_t11_p_2, z_B_9_t11_m_2), (z_B_9_t11_p_3, z_B_9_t11_m_3), (z_B_9_t11_p_4, z_B_9_t11_m_4), (z_B_9_t11_p_5, z_B_9_t11_m_5)].getD (i - q) (0, 0)).1 ([(z_B_9_t11_p_0, z_B_9_t11_m_0), (z_B_9_t11_p_1, z_B_9_t11_m_1), (z_B_9_t11_p_2, z_B_9_t11_m_2), (z_B_9_t11_p_3, z_B_9_t11_m_3), (z_B_9_t11_p_4, z_B_9_t11_m_4), (z_B_9_t11_p_5, z_B_9_t11_m_5)].getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i) = ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 (ev_B_11_EpFn q) (ev_B_11_EmFn q) (j - 1024) : ℝ) / 2 ^ 64 else 0) * (if i - q < 6 then (laneInt 80 (ft_B_11_TpFn (i - q)) (ft_B_11_TmFn (i - q)) (j % 4096) : ℝ) / 2 ^ 64 else 0)) * u ^ i := by
  have hmod_eq : 3328 + t = j % 4096 := by omega
  have hoff_eq : 2304 + t = j - 1024 := by omega
  refine Finset.sum_congr rfl fun i _ => congrArg (· * u ^ i) (Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) ?_ ?_)
  · match q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_B_9_e11_p_0_eq, z_B_9_e11_m_0_eq, laneInt_sliceL 80 2304 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_9_e11_p_1_eq, z_B_9_e11_m_1_eq, laneInt_sliceL 80 2304 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_9_e11_p_2_eq, z_B_9_e11_m_2_eq, laneInt_sliceL 80 2304 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_9_e11_p_3_eq, z_B_9_e11_m_3_eq, laneInt_sliceL 80 2304 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | _ + 4 => simp
  · match i - q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_B_9_t11_p_0_eq, z_B_9_t11_m_0_eq, laneInt_sliceL 80 3328 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_9_t11_p_1_eq, z_B_9_t11_m_1_eq, laneInt_sliceL 80 3328 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_9_t11_p_2_eq, z_B_9_t11_m_2_eq, laneInt_sliceL 80 3328 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_9_t11_p_3_eq, z_B_9_t11_m_3_eq, laneInt_sliceL 80 3328 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 4 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_9_t11_p_4_eq, z_B_9_t11_m_4_eq, laneInt_sliceL 80 3328 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 5 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_9_t11_p_5_eq, z_B_9_t11_m_5_eq, laneInt_sliceL 80 3328 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | _ + 6 => simp

lemma shard_B_9 : ∀ y : ℝ, (2 * (3328 : ℝ) - 1) / (2 * 64) ≤ y → y ≤ (2 * (3584 : ℝ) - 1) / (2 * 64) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 64) (j0 := 3328) (j1 := 3584) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 3328 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 64 + u / (2 * 64) with hy_def
  have hy_ge : (2 * (3328 : ℝ) - 1) / (2 * 64) ≤ y := by (have hjR : (3328 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 3152309713175103095218989430851 8 256 zone_B_9_bs _ zone_B_9_fs zone_B_9_ok t ht hu
  have hsum_sp := shard_B_9_sp hj1 ht ht_def
  have hlen_bs : zone_B_9_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_B_9_bs.getD i (0, 0)).1 (zone_B_9_bs.getD i (0, 0)).2 t : ℝ)) _ zone_B_9_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_B_9_bs.getD i (0, 0)).1 (zone_B_9_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (6 + 1), (laneInt 80 (sp_B_0_BpFn p) (sp_B_0_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (7 + 1), (laneInt 80 (sp_B_1_BpFn p) (sp_B_1_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (8 + 1), (laneInt 80 (sp_B_2_BpFn p) (sp_B_2_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (8 + 1), (laneInt 80 (sp_B_3_BpFn p) (sp_B_3_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (9 + 1), (laneInt 80 (sp_B_4_BpFn p) (sp_B_4_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_B_5_BpFn p) (sp_B_5_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_B_6_BpFn p) (sp_B_6_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (13 + 1), (laneInt 80 (sp_B_7_BpFn p) (sp_B_7_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_B_9_bs.getD i (0, 0)).1 (zone_B_9_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 7 then (laneInt 80 (sp_B_0_BpFn i) (sp_B_0_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 8 then (laneInt 80 (sp_B_1_BpFn i) (sp_B_1_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 9 then (laneInt 80 (sp_B_2_BpFn i) (sp_B_2_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 9 then (laneInt 80 (sp_B_3_BpFn i) (sp_B_3_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 10 then (laneInt 80 (sp_B_4_BpFn i) (sp_B_4_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_B_5_BpFn i) (sp_B_5_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_B_6_BpFn i) (sp_B_6_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 14 then (laneInt 80 (sp_B_7_BpFn i) (sp_B_7_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_B (14 + 1) (6 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (7 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (13 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_B y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
  have hsp0 := sp_B_0_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp0
  have hft0 := ft_om_B_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_B_1_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp1
  have hft1 := ft_om_B_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_B_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_om_B_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_B_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_om_B_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_B_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_om_B_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_B_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_om_B_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_B_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
  have hft6 := ft_om_B_6 (y := y) (by linarith only [hy_ge])
  have hsp7 := sp_B_7_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp7
  have hft7 := ft_om_B_7 (y := y) (by linarith only [hy_ge])
  have hsp8 := sp_post_B_8 (y := y) (by linarith only [hy_ge])
  have hft8 := ft_post_B_8 (y := y) (by linarith only [hy_ge])
  have hsp9 := sp_om_B_9 (y := y) (by linarith only [hy_ge])
  have hft9 := ft_post_B_9 (y := y) (by linarith only [hy_ge])
  have hsp10 := sp_om_B_10 (y := y) (by linarith only [hy_ge])
  have hft10 := ft_post_B_10 (y := y) (by linarith only [hy_ge])
  have hsp11 := sp_om_B_11 (y := y) (by linarith only [hy_ge])
  have hft11 := ft_B_11_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hft11
  simp only [zone_B_9_fs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hck
  rw [shard_B_9_ft_11 hj1 ht ht_def u] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_B_10_sp {j t : ℕ} (_hj1 : 3584 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 3584) :
    ∀ i < 15, (laneInt 80 (zone_B_10_bs.getD i (0, 0)).1 (zone_B_10_bs.getD i (0, 0)).2 t : ℝ) = (if i < 8 then (laneInt 80 (sp_B_1_BpFn i) (sp_B_1_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 9 then (laneInt 80 (sp_B_2_BpFn i) (sp_B_2_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 9 then (laneInt 80 (sp_B_3_BpFn i) (sp_B_3_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 10 then (laneInt 80 (sp_B_4_BpFn i) (sp_B_4_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_B_5_BpFn i) (sp_B_5_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_B_6_BpFn i) (sp_B_6_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 14 then (laneInt 80 (sp_B_7_BpFn i) (sp_B_7_BmFn i) (j - 1024) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_1_Bp_0, sliceL 80 2560 256 sp_B_1_Bm_0), (sliceL 80 2560 256 sp_B_2_Bp_0, sliceL 80 2560 256 sp_B_2_Bm_0), (sliceL 80 2560 256 sp_B_3_Bp_0, sliceL 80 2560 256 sp_B_3_Bm_0), (sliceL 80 2560 256 sp_B_4_Bp_0, sliceL 80 2560 256 sp_B_4_Bm_0), (sliceL 80 2560 256 sp_B_5_Bp_0, sliceL 80 2560 256 sp_B_5_Bm_0), (sliceL 80 2560 256 sp_B_6_Bp_0, sliceL 80 2560 256 sp_B_6_Bm_0), (sliceL 80 2560 256 sp_B_7_Bp_0, sliceL 80 2560 256 sp_B_7_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 0 (0, 0)).1 (zone_B_10_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_1_Bp_0, sliceL 80 2560 256 sp_B_1_Bm_0), (sliceL 80 2560 256 sp_B_2_Bp_0, sliceL 80 2560 256 sp_B_2_Bm_0), (sliceL 80 2560 256 sp_B_3_Bp_0, sliceL 80 2560 256 sp_B_3_Bm_0), (sliceL 80 2560 256 sp_B_4_Bp_0, sliceL 80 2560 256 sp_B_4_Bm_0), (sliceL 80 2560 256 sp_B_5_Bp_0, sliceL 80 2560 256 sp_B_5_Bm_0), (sliceL 80 2560 256 sp_B_6_Bp_0, sliceL 80 2560 256 sp_B_6_Bm_0), (sliceL 80 2560 256 sp_B_7_Bp_0, sliceL 80 2560 256 sp_B_7_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_0 z_B_10_bm_0 t : ℝ) = _; rw [z_B_10_bp_0_eq, z_B_10_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_1_Bp_1, sliceL 80 2560 256 sp_B_1_Bm_1), (sliceL 80 2560 256 sp_B_2_Bp_1, sliceL 80 2560 256 sp_B_2_Bm_1), (sliceL 80 2560 256 sp_B_3_Bp_1, sliceL 80 2560 256 sp_B_3_Bm_1), (sliceL 80 2560 256 sp_B_4_Bp_1, sliceL 80 2560 256 sp_B_4_Bm_1), (sliceL 80 2560 256 sp_B_5_Bp_1, sliceL 80 2560 256 sp_B_5_Bm_1), (sliceL 80 2560 256 sp_B_6_Bp_1, sliceL 80 2560 256 sp_B_6_Bm_1), (sliceL 80 2560 256 sp_B_7_Bp_1, sliceL 80 2560 256 sp_B_7_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 1 (0, 0)).1 (zone_B_10_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_1_Bp_1, sliceL 80 2560 256 sp_B_1_Bm_1), (sliceL 80 2560 256 sp_B_2_Bp_1, sliceL 80 2560 256 sp_B_2_Bm_1), (sliceL 80 2560 256 sp_B_3_Bp_1, sliceL 80 2560 256 sp_B_3_Bm_1), (sliceL 80 2560 256 sp_B_4_Bp_1, sliceL 80 2560 256 sp_B_4_Bm_1), (sliceL 80 2560 256 sp_B_5_Bp_1, sliceL 80 2560 256 sp_B_5_Bm_1), (sliceL 80 2560 256 sp_B_6_Bp_1, sliceL 80 2560 256 sp_B_6_Bm_1), (sliceL 80 2560 256 sp_B_7_Bp_1, sliceL 80 2560 256 sp_B_7_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_1 z_B_10_bm_1 t : ℝ) = _; rw [z_B_10_bp_1_eq, z_B_10_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_1_Bp_2, sliceL 80 2560 256 sp_B_1_Bm_2), (sliceL 80 2560 256 sp_B_2_Bp_2, sliceL 80 2560 256 sp_B_2_Bm_2), (sliceL 80 2560 256 sp_B_3_Bp_2, sliceL 80 2560 256 sp_B_3_Bm_2), (sliceL 80 2560 256 sp_B_4_Bp_2, sliceL 80 2560 256 sp_B_4_Bm_2), (sliceL 80 2560 256 sp_B_5_Bp_2, sliceL 80 2560 256 sp_B_5_Bm_2), (sliceL 80 2560 256 sp_B_6_Bp_2, sliceL 80 2560 256 sp_B_6_Bm_2), (sliceL 80 2560 256 sp_B_7_Bp_2, sliceL 80 2560 256 sp_B_7_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 2 (0, 0)).1 (zone_B_10_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_1_Bp_2, sliceL 80 2560 256 sp_B_1_Bm_2), (sliceL 80 2560 256 sp_B_2_Bp_2, sliceL 80 2560 256 sp_B_2_Bm_2), (sliceL 80 2560 256 sp_B_3_Bp_2, sliceL 80 2560 256 sp_B_3_Bm_2), (sliceL 80 2560 256 sp_B_4_Bp_2, sliceL 80 2560 256 sp_B_4_Bm_2), (sliceL 80 2560 256 sp_B_5_Bp_2, sliceL 80 2560 256 sp_B_5_Bm_2), (sliceL 80 2560 256 sp_B_6_Bp_2, sliceL 80 2560 256 sp_B_6_Bm_2), (sliceL 80 2560 256 sp_B_7_Bp_2, sliceL 80 2560 256 sp_B_7_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_2 z_B_10_bm_2 t : ℝ) = _; rw [z_B_10_bp_2_eq, z_B_10_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_1_Bp_3, sliceL 80 2560 256 sp_B_1_Bm_3), (sliceL 80 2560 256 sp_B_2_Bp_3, sliceL 80 2560 256 sp_B_2_Bm_3), (sliceL 80 2560 256 sp_B_3_Bp_3, sliceL 80 2560 256 sp_B_3_Bm_3), (sliceL 80 2560 256 sp_B_4_Bp_3, sliceL 80 2560 256 sp_B_4_Bm_3), (sliceL 80 2560 256 sp_B_5_Bp_3, sliceL 80 2560 256 sp_B_5_Bm_3), (sliceL 80 2560 256 sp_B_6_Bp_3, sliceL 80 2560 256 sp_B_6_Bm_3), (sliceL 80 2560 256 sp_B_7_Bp_3, sliceL 80 2560 256 sp_B_7_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 3 (0, 0)).1 (zone_B_10_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_1_Bp_3, sliceL 80 2560 256 sp_B_1_Bm_3), (sliceL 80 2560 256 sp_B_2_Bp_3, sliceL 80 2560 256 sp_B_2_Bm_3), (sliceL 80 2560 256 sp_B_3_Bp_3, sliceL 80 2560 256 sp_B_3_Bm_3), (sliceL 80 2560 256 sp_B_4_Bp_3, sliceL 80 2560 256 sp_B_4_Bm_3), (sliceL 80 2560 256 sp_B_5_Bp_3, sliceL 80 2560 256 sp_B_5_Bm_3), (sliceL 80 2560 256 sp_B_6_Bp_3, sliceL 80 2560 256 sp_B_6_Bm_3), (sliceL 80 2560 256 sp_B_7_Bp_3, sliceL 80 2560 256 sp_B_7_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_3 z_B_10_bm_3 t : ℝ) = _; rw [z_B_10_bp_3_eq, z_B_10_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_1_Bp_4, sliceL 80 2560 256 sp_B_1_Bm_4), (sliceL 80 2560 256 sp_B_2_Bp_4, sliceL 80 2560 256 sp_B_2_Bm_4), (sliceL 80 2560 256 sp_B_3_Bp_4, sliceL 80 2560 256 sp_B_3_Bm_4), (sliceL 80 2560 256 sp_B_4_Bp_4, sliceL 80 2560 256 sp_B_4_Bm_4), (sliceL 80 2560 256 sp_B_5_Bp_4, sliceL 80 2560 256 sp_B_5_Bm_4), (sliceL 80 2560 256 sp_B_6_Bp_4, sliceL 80 2560 256 sp_B_6_Bm_4), (sliceL 80 2560 256 sp_B_7_Bp_4, sliceL 80 2560 256 sp_B_7_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 4 (0, 0)).1 (zone_B_10_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_1_Bp_4, sliceL 80 2560 256 sp_B_1_Bm_4), (sliceL 80 2560 256 sp_B_2_Bp_4, sliceL 80 2560 256 sp_B_2_Bm_4), (sliceL 80 2560 256 sp_B_3_Bp_4, sliceL 80 2560 256 sp_B_3_Bm_4), (sliceL 80 2560 256 sp_B_4_Bp_4, sliceL 80 2560 256 sp_B_4_Bm_4), (sliceL 80 2560 256 sp_B_5_Bp_4, sliceL 80 2560 256 sp_B_5_Bm_4), (sliceL 80 2560 256 sp_B_6_Bp_4, sliceL 80 2560 256 sp_B_6_Bm_4), (sliceL 80 2560 256 sp_B_7_Bp_4, sliceL 80 2560 256 sp_B_7_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_4 z_B_10_bm_4 t : ℝ) = _; rw [z_B_10_bp_4_eq, z_B_10_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_1_Bp_5, sliceL 80 2560 256 sp_B_1_Bm_5), (sliceL 80 2560 256 sp_B_2_Bp_5, sliceL 80 2560 256 sp_B_2_Bm_5), (sliceL 80 2560 256 sp_B_3_Bp_5, sliceL 80 2560 256 sp_B_3_Bm_5), (sliceL 80 2560 256 sp_B_4_Bp_5, sliceL 80 2560 256 sp_B_4_Bm_5), (sliceL 80 2560 256 sp_B_5_Bp_5, sliceL 80 2560 256 sp_B_5_Bm_5), (sliceL 80 2560 256 sp_B_6_Bp_5, sliceL 80 2560 256 sp_B_6_Bm_5), (sliceL 80 2560 256 sp_B_7_Bp_5, sliceL 80 2560 256 sp_B_7_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 5 (0, 0)).1 (zone_B_10_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_1_Bp_5, sliceL 80 2560 256 sp_B_1_Bm_5), (sliceL 80 2560 256 sp_B_2_Bp_5, sliceL 80 2560 256 sp_B_2_Bm_5), (sliceL 80 2560 256 sp_B_3_Bp_5, sliceL 80 2560 256 sp_B_3_Bm_5), (sliceL 80 2560 256 sp_B_4_Bp_5, sliceL 80 2560 256 sp_B_4_Bm_5), (sliceL 80 2560 256 sp_B_5_Bp_5, sliceL 80 2560 256 sp_B_5_Bm_5), (sliceL 80 2560 256 sp_B_6_Bp_5, sliceL 80 2560 256 sp_B_6_Bm_5), (sliceL 80 2560 256 sp_B_7_Bp_5, sliceL 80 2560 256 sp_B_7_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_5 z_B_10_bm_5 t : ℝ) = _; rw [z_B_10_bp_5_eq, z_B_10_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_1_Bp_6, sliceL 80 2560 256 sp_B_1_Bm_6), (sliceL 80 2560 256 sp_B_2_Bp_6, sliceL 80 2560 256 sp_B_2_Bm_6), (sliceL 80 2560 256 sp_B_3_Bp_6, sliceL 80 2560 256 sp_B_3_Bm_6), (sliceL 80 2560 256 sp_B_4_Bp_6, sliceL 80 2560 256 sp_B_4_Bm_6), (sliceL 80 2560 256 sp_B_5_Bp_6, sliceL 80 2560 256 sp_B_5_Bm_6), (sliceL 80 2560 256 sp_B_6_Bp_6, sliceL 80 2560 256 sp_B_6_Bm_6), (sliceL 80 2560 256 sp_B_7_Bp_6, sliceL 80 2560 256 sp_B_7_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 6 (0, 0)).1 (zone_B_10_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_1_Bp_6, sliceL 80 2560 256 sp_B_1_Bm_6), (sliceL 80 2560 256 sp_B_2_Bp_6, sliceL 80 2560 256 sp_B_2_Bm_6), (sliceL 80 2560 256 sp_B_3_Bp_6, sliceL 80 2560 256 sp_B_3_Bm_6), (sliceL 80 2560 256 sp_B_4_Bp_6, sliceL 80 2560 256 sp_B_4_Bm_6), (sliceL 80 2560 256 sp_B_5_Bp_6, sliceL 80 2560 256 sp_B_5_Bm_6), (sliceL 80 2560 256 sp_B_6_Bp_6, sliceL 80 2560 256 sp_B_6_Bm_6), (sliceL 80 2560 256 sp_B_7_Bp_6, sliceL 80 2560 256 sp_B_7_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_6 z_B_10_bm_6 t : ℝ) = _; rw [z_B_10_bp_6_eq, z_B_10_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_1_Bp_7, sliceL 80 2560 256 sp_B_1_Bm_7), (sliceL 80 2560 256 sp_B_2_Bp_7, sliceL 80 2560 256 sp_B_2_Bm_7), (sliceL 80 2560 256 sp_B_3_Bp_7, sliceL 80 2560 256 sp_B_3_Bm_7), (sliceL 80 2560 256 sp_B_4_Bp_7, sliceL 80 2560 256 sp_B_4_Bm_7), (sliceL 80 2560 256 sp_B_5_Bp_7, sliceL 80 2560 256 sp_B_5_Bm_7), (sliceL 80 2560 256 sp_B_6_Bp_7, sliceL 80 2560 256 sp_B_6_Bm_7), (sliceL 80 2560 256 sp_B_7_Bp_7, sliceL 80 2560 256 sp_B_7_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 7 (0, 0)).1 (zone_B_10_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_1_Bp_7, sliceL 80 2560 256 sp_B_1_Bm_7), (sliceL 80 2560 256 sp_B_2_Bp_7, sliceL 80 2560 256 sp_B_2_Bm_7), (sliceL 80 2560 256 sp_B_3_Bp_7, sliceL 80 2560 256 sp_B_3_Bm_7), (sliceL 80 2560 256 sp_B_4_Bp_7, sliceL 80 2560 256 sp_B_4_Bm_7), (sliceL 80 2560 256 sp_B_5_Bp_7, sliceL 80 2560 256 sp_B_5_Bm_7), (sliceL 80 2560 256 sp_B_6_Bp_7, sliceL 80 2560 256 sp_B_6_Bm_7), (sliceL 80 2560 256 sp_B_7_Bp_7, sliceL 80 2560 256 sp_B_7_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_7 z_B_10_bm_7 t : ℝ) = _; rw [z_B_10_bp_7_eq, z_B_10_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_2_Bp_8, sliceL 80 2560 256 sp_B_2_Bm_8), (sliceL 80 2560 256 sp_B_3_Bp_8, sliceL 80 2560 256 sp_B_3_Bm_8), (sliceL 80 2560 256 sp_B_4_Bp_8, sliceL 80 2560 256 sp_B_4_Bm_8), (sliceL 80 2560 256 sp_B_5_Bp_8, sliceL 80 2560 256 sp_B_5_Bm_8), (sliceL 80 2560 256 sp_B_6_Bp_8, sliceL 80 2560 256 sp_B_6_Bm_8), (sliceL 80 2560 256 sp_B_7_Bp_8, sliceL 80 2560 256 sp_B_7_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 8 (0, 0)).1 (zone_B_10_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_2_Bp_8, sliceL 80 2560 256 sp_B_2_Bm_8), (sliceL 80 2560 256 sp_B_3_Bp_8, sliceL 80 2560 256 sp_B_3_Bm_8), (sliceL 80 2560 256 sp_B_4_Bp_8, sliceL 80 2560 256 sp_B_4_Bm_8), (sliceL 80 2560 256 sp_B_5_Bp_8, sliceL 80 2560 256 sp_B_5_Bm_8), (sliceL 80 2560 256 sp_B_6_Bp_8, sliceL 80 2560 256 sp_B_6_Bm_8), (sliceL 80 2560 256 sp_B_7_Bp_8, sliceL 80 2560 256 sp_B_7_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_8 z_B_10_bm_8 t : ℝ) = _; rw [z_B_10_bp_8_eq, z_B_10_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_4_Bp_9, sliceL 80 2560 256 sp_B_4_Bm_9), (sliceL 80 2560 256 sp_B_5_Bp_9, sliceL 80 2560 256 sp_B_5_Bm_9), (sliceL 80 2560 256 sp_B_6_Bp_9, sliceL 80 2560 256 sp_B_6_Bm_9), (sliceL 80 2560 256 sp_B_7_Bp_9, sliceL 80 2560 256 sp_B_7_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 9 (0, 0)).1 (zone_B_10_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_4_Bp_9, sliceL 80 2560 256 sp_B_4_Bm_9), (sliceL 80 2560 256 sp_B_5_Bp_9, sliceL 80 2560 256 sp_B_5_Bm_9), (sliceL 80 2560 256 sp_B_6_Bp_9, sliceL 80 2560 256 sp_B_6_Bm_9), (sliceL 80 2560 256 sp_B_7_Bp_9, sliceL 80 2560 256 sp_B_7_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_9 z_B_10_bm_9 t : ℝ) = _; rw [z_B_10_bp_9_eq, z_B_10_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_5_Bp_10, sliceL 80 2560 256 sp_B_5_Bm_10), (sliceL 80 2560 256 sp_B_6_Bp_10, sliceL 80 2560 256 sp_B_6_Bm_10), (sliceL 80 2560 256 sp_B_7_Bp_10, sliceL 80 2560 256 sp_B_7_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 10 (0, 0)).1 (zone_B_10_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_5_Bp_10, sliceL 80 2560 256 sp_B_5_Bm_10), (sliceL 80 2560 256 sp_B_6_Bp_10, sliceL 80 2560 256 sp_B_6_Bm_10), (sliceL 80 2560 256 sp_B_7_Bp_10, sliceL 80 2560 256 sp_B_7_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_10 z_B_10_bm_10 t : ℝ) = _; rw [z_B_10_bp_10_eq, z_B_10_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_5_Bp_11, sliceL 80 2560 256 sp_B_5_Bm_11), (sliceL 80 2560 256 sp_B_6_Bp_11, sliceL 80 2560 256 sp_B_6_Bm_11), (sliceL 80 2560 256 sp_B_7_Bp_11, sliceL 80 2560 256 sp_B_7_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 11 (0, 0)).1 (zone_B_10_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_5_Bp_11, sliceL 80 2560 256 sp_B_5_Bm_11), (sliceL 80 2560 256 sp_B_6_Bp_11, sliceL 80 2560 256 sp_B_6_Bm_11), (sliceL 80 2560 256 sp_B_7_Bp_11, sliceL 80 2560 256 sp_B_7_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_11 z_B_10_bm_11 t : ℝ) = _; rw [z_B_10_bp_11_eq, z_B_10_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_6_Bp_12, sliceL 80 2560 256 sp_B_6_Bm_12), (sliceL 80 2560 256 sp_B_7_Bp_12, sliceL 80 2560 256 sp_B_7_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 12 (0, 0)).1 (zone_B_10_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_6_Bp_12, sliceL 80 2560 256 sp_B_6_Bm_12), (sliceL 80 2560 256 sp_B_7_Bp_12, sliceL 80 2560 256 sp_B_7_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_12 z_B_10_bm_12 t : ℝ) = _; rw [z_B_10_bp_12_eq, z_B_10_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2560 256 sp_B_7_Bp_13, sliceL 80 2560 256 sp_B_7_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_10_bs.getD 13 (0, 0)).1 (zone_B_10_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 2560 256 sp_B_7_Bp_13, sliceL 80 2560 256 sp_B_7_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_10_bp_13 z_B_10_bm_13 t : ℝ) = _; rw [z_B_10_bp_13_eq, z_B_10_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, laneInt_sliceL 80 2560 256 _ _ t _ht, show 2560 + t = j - 1024 by omega, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num
  | 14 => simp [zone_B_10_bs, laneInt, lane_zero]
  | _ + 15 => omega

private lemma shard_B_10_ft_11 {j t : ℕ} (_hj1 : 3584 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 3584) (u : ℝ) :
    (∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 ([(z_B_10_e11_p_0, z_B_10_e11_m_0), (z_B_10_e11_p_1, z_B_10_e11_m_1), (z_B_10_e11_p_2, z_B_10_e11_m_2), (z_B_10_e11_p_3, z_B_10_e11_m_3)].getD q (0, 0)).1 ([(z_B_10_e11_p_0, z_B_10_e11_m_0), (z_B_10_e11_p_1, z_B_10_e11_m_1), (z_B_10_e11_p_2, z_B_10_e11_m_2), (z_B_10_e11_p_3, z_B_10_e11_m_3)].getD q (0, 0)).2 t : ℝ) / 2 ^ 64 else 0) * (if i - q < 6 then (laneInt 80 ([(z_B_10_t11_p_0, z_B_10_t11_m_0), (z_B_10_t11_p_1, z_B_10_t11_m_1), (z_B_10_t11_p_2, z_B_10_t11_m_2), (z_B_10_t11_p_3, z_B_10_t11_m_3), (z_B_10_t11_p_4, z_B_10_t11_m_4), (z_B_10_t11_p_5, z_B_10_t11_m_5)].getD (i - q) (0, 0)).1 ([(z_B_10_t11_p_0, z_B_10_t11_m_0), (z_B_10_t11_p_1, z_B_10_t11_m_1), (z_B_10_t11_p_2, z_B_10_t11_m_2), (z_B_10_t11_p_3, z_B_10_t11_m_3), (z_B_10_t11_p_4, z_B_10_t11_m_4), (z_B_10_t11_p_5, z_B_10_t11_m_5)].getD (i - q) (0, 0)).2 t : ℝ) / 2 ^ 64 else 0)) * u ^ i) = ∑ i ∈ range (14 + 1), (∑ q ∈ range (i + 1), (if q < 4 then (laneInt 80 (ev_B_11_EpFn q) (ev_B_11_EmFn q) (j - 1024) : ℝ) / 2 ^ 64 else 0) * (if i - q < 6 then (laneInt 80 (ft_B_11_TpFn (i - q)) (ft_B_11_TmFn (i - q)) (j % 4096) : ℝ) / 2 ^ 64 else 0)) * u ^ i := by
  have hmod_eq : 3584 + t = j % 4096 := by omega
  have hoff_eq : 2560 + t = j - 1024 := by omega
  refine Finset.sum_congr rfl fun i _ => congrArg (· * u ^ i) (Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) ?_ ?_)
  · match q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_B_10_e11_p_0_eq, z_B_10_e11_m_0_eq, laneInt_sliceL 80 2560 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_10_e11_p_1_eq, z_B_10_e11_m_1_eq, laneInt_sliceL 80 2560 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_10_e11_p_2_eq, z_B_10_e11_m_2_eq, laneInt_sliceL 80 2560 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_10_e11_p_3_eq, z_B_10_e11_m_3_eq, laneInt_sliceL 80 2560 256 _ _ t _ht, hoff_eq, ev_B_11_EpFn, ev_B_11_EmFn] | _ + 4 => simp
  · match i - q with | 0 => simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, z_B_10_t11_p_0_eq, z_B_10_t11_m_0_eq, laneInt_sliceL 80 3584 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 1 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_10_t11_p_1_eq, z_B_10_t11_m_1_eq, laneInt_sliceL 80 3584 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 2 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_10_t11_p_2_eq, z_B_10_t11_m_2_eq, laneInt_sliceL 80 3584 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 3 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_10_t11_p_3_eq, z_B_10_t11_m_3_eq, laneInt_sliceL 80 3584 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 4 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_10_t11_p_4_eq, z_B_10_t11_m_4_eq, laneInt_sliceL 80 3584 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | 5 => simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, z_B_10_t11_p_5_eq, z_B_10_t11_m_5_eq, laneInt_sliceL 80 3584 256 _ _ t _ht, hmod_eq, ft_B_11_TpFn, ft_B_11_TmFn] | _ + 6 => simp

lemma shard_B_10 : ∀ y : ℝ, (2 * (3584 : ℝ) - 1) / (2 * 64) ≤ y → y ≤ (2 * (3840 : ℝ) - 1) / (2 * 64) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 64) (j0 := 3584) (j1 := 3840) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 3584 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 64 + u / (2 * 64) with hy_def
  have hy_ge : (2 * (3584 : ℝ) - 1) / (2 * 64) ≤ y := by (have hjR : (3584 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 2730536233533278761849707826418 8 256 zone_B_10_bs _ zone_B_10_fs zone_B_10_ok t ht hu
  have hsum_sp := shard_B_10_sp hj1 ht ht_def
  have hlen_bs : zone_B_10_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_B_10_bs.getD i (0, 0)).1 (zone_B_10_bs.getD i (0, 0)).2 t : ℝ)) _ zone_B_10_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_B_10_bs.getD i (0, 0)).1 (zone_B_10_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (7 + 1), (laneInt 80 (sp_B_1_BpFn p) (sp_B_1_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (8 + 1), (laneInt 80 (sp_B_2_BpFn p) (sp_B_2_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (8 + 1), (laneInt 80 (sp_B_3_BpFn p) (sp_B_3_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (9 + 1), (laneInt 80 (sp_B_4_BpFn p) (sp_B_4_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_B_5_BpFn p) (sp_B_5_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_B_6_BpFn p) (sp_B_6_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (13 + 1), (laneInt 80 (sp_B_7_BpFn p) (sp_B_7_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_B_10_bs.getD i (0, 0)).1 (zone_B_10_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 8 then (laneInt 80 (sp_B_1_BpFn i) (sp_B_1_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 9 then (laneInt 80 (sp_B_2_BpFn i) (sp_B_2_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 9 then (laneInt 80 (sp_B_3_BpFn i) (sp_B_3_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 10 then (laneInt 80 (sp_B_4_BpFn i) (sp_B_4_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_B_5_BpFn i) (sp_B_5_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_B_6_BpFn i) (sp_B_6_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 14 then (laneInt 80 (sp_B_7_BpFn i) (sp_B_7_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_B (14 + 1) (7 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (13 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_B y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
  have hsp0 := sp_post_B_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_B_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_B_1_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp1
  have hft1 := ft_om_B_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_B_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_om_B_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_B_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_om_B_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_B_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_om_B_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_B_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_om_B_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_B_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
  have hft6 := ft_om_B_6 (y := y) (by linarith only [hy_ge])
  have hsp7 := sp_B_7_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp7
  have hft7 := ft_om_B_7 (y := y) (by linarith only [hy_ge])
  have hsp8 := sp_post_B_8 (y := y) (by linarith only [hy_ge])
  have hft8 := ft_post_B_8 (y := y) (by linarith only [hy_ge])
  have hsp9 := sp_om_B_9 (y := y) (by linarith only [hy_ge])
  have hft9 := ft_post_B_9 (y := y) (by linarith only [hy_ge])
  have hsp10 := sp_om_B_10 (y := y) (by linarith only [hy_ge])
  have hft10 := ft_post_B_10 (y := y) (by linarith only [hy_ge])
  have hsp11 := sp_om_B_11 (y := y) (by linarith only [hy_ge])
  have hft11 := ft_B_11_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hft11
  simp only [zone_B_10_fs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hck
  rw [shard_B_10_ft_11 hj1 ht ht_def u] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

private lemma shard_B_11_sp {j t : ℕ} (_hj1 : 3840 ≤ j) (_ht : t < 256) (_ht_eq : t = j - 3840) :
    ∀ i < 15, (laneInt 80 (zone_B_11_bs.getD i (0, 0)).1 (zone_B_11_bs.getD i (0, 0)).2 t : ℝ) = (if i < 8 then (laneInt 80 (sp_B_1_BpFn i) (sp_B_1_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 9 then (laneInt 80 (sp_B_2_BpFn i) (sp_B_2_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 9 then (laneInt 80 (sp_B_3_BpFn i) (sp_B_3_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 10 then (laneInt 80 (sp_B_4_BpFn i) (sp_B_4_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 12 then (laneInt 80 (sp_B_5_BpFn i) (sp_B_5_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 13 then (laneInt 80 (sp_B_6_BpFn i) (sp_B_6_BmFn i) (j - 1024) : ℝ) else 0) + (if i < 14 then (laneInt 80 (sp_B_7_BpFn i) (sp_B_7_BmFn i) (j - 1024) : ℝ) else 0) := by
  intro i hi; match i with
  | 0 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_1_Bp_0, sliceL 80 2816 256 sp_B_1_Bm_0), (sliceL 80 2816 256 sp_B_2_Bp_0, sliceL 80 2816 256 sp_B_2_Bm_0), (sliceL 80 2816 256 sp_B_3_Bp_0, sliceL 80 2816 256 sp_B_3_Bm_0), (sliceL 80 2816 256 sp_B_4_Bp_0, sliceL 80 2816 256 sp_B_4_Bm_0), (sliceL 80 2816 256 sp_B_5_Bp_0, sliceL 80 2816 256 sp_B_5_Bm_0), (sliceL 80 2816 256 sp_B_6_Bp_0, sliceL 80 2816 256 sp_B_6_Bm_0), (sliceL 80 2816 256 sp_B_7_Bp_0, sliceL 80 2816 256 sp_B_7_Bm_0)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 0 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 0 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 0 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 0 (0, 0)).1 (zone_B_11_bs.getD 0 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_1_Bp_0, sliceL 80 2816 256 sp_B_1_Bm_0), (sliceL 80 2816 256 sp_B_2_Bp_0, sliceL 80 2816 256 sp_B_2_Bm_0), (sliceL 80 2816 256 sp_B_3_Bp_0, sliceL 80 2816 256 sp_B_3_Bm_0), (sliceL 80 2816 256 sp_B_4_Bp_0, sliceL 80 2816 256 sp_B_4_Bm_0), (sliceL 80 2816 256 sp_B_5_Bp_0, sliceL 80 2816 256 sp_B_5_Bm_0), (sliceL 80 2816 256 sp_B_6_Bp_0, sliceL 80 2816 256 sp_B_6_Bm_0), (sliceL 80 2816 256 sp_B_7_Bp_0, sliceL 80 2816 256 sp_B_7_Bm_0)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_0 z_B_11_bm_0 t : ℝ) = _; rw [z_B_11_bp_0_eq, z_B_11_bm_0_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 1 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_1_Bp_1, sliceL 80 2816 256 sp_B_1_Bm_1), (sliceL 80 2816 256 sp_B_2_Bp_1, sliceL 80 2816 256 sp_B_2_Bm_1), (sliceL 80 2816 256 sp_B_3_Bp_1, sliceL 80 2816 256 sp_B_3_Bm_1), (sliceL 80 2816 256 sp_B_4_Bp_1, sliceL 80 2816 256 sp_B_4_Bm_1), (sliceL 80 2816 256 sp_B_5_Bp_1, sliceL 80 2816 256 sp_B_5_Bm_1), (sliceL 80 2816 256 sp_B_6_Bp_1, sliceL 80 2816 256 sp_B_6_Bm_1), (sliceL 80 2816 256 sp_B_7_Bp_1, sliceL 80 2816 256 sp_B_7_Bm_1)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 1 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 1 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 1 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 1 (0, 0)).1 (zone_B_11_bs.getD 1 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_1_Bp_1, sliceL 80 2816 256 sp_B_1_Bm_1), (sliceL 80 2816 256 sp_B_2_Bp_1, sliceL 80 2816 256 sp_B_2_Bm_1), (sliceL 80 2816 256 sp_B_3_Bp_1, sliceL 80 2816 256 sp_B_3_Bm_1), (sliceL 80 2816 256 sp_B_4_Bp_1, sliceL 80 2816 256 sp_B_4_Bm_1), (sliceL 80 2816 256 sp_B_5_Bp_1, sliceL 80 2816 256 sp_B_5_Bm_1), (sliceL 80 2816 256 sp_B_6_Bp_1, sliceL 80 2816 256 sp_B_6_Bm_1), (sliceL 80 2816 256 sp_B_7_Bp_1, sliceL 80 2816 256 sp_B_7_Bm_1)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_1 z_B_11_bm_1 t : ℝ) = _; rw [z_B_11_bp_1_eq, z_B_11_bm_1_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 2 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_1_Bp_2, sliceL 80 2816 256 sp_B_1_Bm_2), (sliceL 80 2816 256 sp_B_2_Bp_2, sliceL 80 2816 256 sp_B_2_Bm_2), (sliceL 80 2816 256 sp_B_3_Bp_2, sliceL 80 2816 256 sp_B_3_Bm_2), (sliceL 80 2816 256 sp_B_4_Bp_2, sliceL 80 2816 256 sp_B_4_Bm_2), (sliceL 80 2816 256 sp_B_5_Bp_2, sliceL 80 2816 256 sp_B_5_Bm_2), (sliceL 80 2816 256 sp_B_6_Bp_2, sliceL 80 2816 256 sp_B_6_Bm_2), (sliceL 80 2816 256 sp_B_7_Bp_2, sliceL 80 2816 256 sp_B_7_Bm_2)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 2 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 2 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 2 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 2 (0, 0)).1 (zone_B_11_bs.getD 2 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_1_Bp_2, sliceL 80 2816 256 sp_B_1_Bm_2), (sliceL 80 2816 256 sp_B_2_Bp_2, sliceL 80 2816 256 sp_B_2_Bm_2), (sliceL 80 2816 256 sp_B_3_Bp_2, sliceL 80 2816 256 sp_B_3_Bm_2), (sliceL 80 2816 256 sp_B_4_Bp_2, sliceL 80 2816 256 sp_B_4_Bm_2), (sliceL 80 2816 256 sp_B_5_Bp_2, sliceL 80 2816 256 sp_B_5_Bm_2), (sliceL 80 2816 256 sp_B_6_Bp_2, sliceL 80 2816 256 sp_B_6_Bm_2), (sliceL 80 2816 256 sp_B_7_Bp_2, sliceL 80 2816 256 sp_B_7_Bm_2)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_2 z_B_11_bm_2 t : ℝ) = _; rw [z_B_11_bp_2_eq, z_B_11_bm_2_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 3 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_1_Bp_3, sliceL 80 2816 256 sp_B_1_Bm_3), (sliceL 80 2816 256 sp_B_2_Bp_3, sliceL 80 2816 256 sp_B_2_Bm_3), (sliceL 80 2816 256 sp_B_3_Bp_3, sliceL 80 2816 256 sp_B_3_Bm_3), (sliceL 80 2816 256 sp_B_4_Bp_3, sliceL 80 2816 256 sp_B_4_Bm_3), (sliceL 80 2816 256 sp_B_5_Bp_3, sliceL 80 2816 256 sp_B_5_Bm_3), (sliceL 80 2816 256 sp_B_6_Bp_3, sliceL 80 2816 256 sp_B_6_Bm_3), (sliceL 80 2816 256 sp_B_7_Bp_3, sliceL 80 2816 256 sp_B_7_Bm_3)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 3 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 3 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 3 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 3 (0, 0)).1 (zone_B_11_bs.getD 3 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_1_Bp_3, sliceL 80 2816 256 sp_B_1_Bm_3), (sliceL 80 2816 256 sp_B_2_Bp_3, sliceL 80 2816 256 sp_B_2_Bm_3), (sliceL 80 2816 256 sp_B_3_Bp_3, sliceL 80 2816 256 sp_B_3_Bm_3), (sliceL 80 2816 256 sp_B_4_Bp_3, sliceL 80 2816 256 sp_B_4_Bm_3), (sliceL 80 2816 256 sp_B_5_Bp_3, sliceL 80 2816 256 sp_B_5_Bm_3), (sliceL 80 2816 256 sp_B_6_Bp_3, sliceL 80 2816 256 sp_B_6_Bm_3), (sliceL 80 2816 256 sp_B_7_Bp_3, sliceL 80 2816 256 sp_B_7_Bm_3)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_3 z_B_11_bm_3 t : ℝ) = _; rw [z_B_11_bp_3_eq, z_B_11_bm_3_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 4 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_1_Bp_4, sliceL 80 2816 256 sp_B_1_Bm_4), (sliceL 80 2816 256 sp_B_2_Bp_4, sliceL 80 2816 256 sp_B_2_Bm_4), (sliceL 80 2816 256 sp_B_3_Bp_4, sliceL 80 2816 256 sp_B_3_Bm_4), (sliceL 80 2816 256 sp_B_4_Bp_4, sliceL 80 2816 256 sp_B_4_Bm_4), (sliceL 80 2816 256 sp_B_5_Bp_4, sliceL 80 2816 256 sp_B_5_Bm_4), (sliceL 80 2816 256 sp_B_6_Bp_4, sliceL 80 2816 256 sp_B_6_Bm_4), (sliceL 80 2816 256 sp_B_7_Bp_4, sliceL 80 2816 256 sp_B_7_Bm_4)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 4 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 4 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 4 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 4 (0, 0)).1 (zone_B_11_bs.getD 4 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_1_Bp_4, sliceL 80 2816 256 sp_B_1_Bm_4), (sliceL 80 2816 256 sp_B_2_Bp_4, sliceL 80 2816 256 sp_B_2_Bm_4), (sliceL 80 2816 256 sp_B_3_Bp_4, sliceL 80 2816 256 sp_B_3_Bm_4), (sliceL 80 2816 256 sp_B_4_Bp_4, sliceL 80 2816 256 sp_B_4_Bm_4), (sliceL 80 2816 256 sp_B_5_Bp_4, sliceL 80 2816 256 sp_B_5_Bm_4), (sliceL 80 2816 256 sp_B_6_Bp_4, sliceL 80 2816 256 sp_B_6_Bm_4), (sliceL 80 2816 256 sp_B_7_Bp_4, sliceL 80 2816 256 sp_B_7_Bm_4)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_4 z_B_11_bm_4 t : ℝ) = _; rw [z_B_11_bp_4_eq, z_B_11_bm_4_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 5 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_1_Bp_5, sliceL 80 2816 256 sp_B_1_Bm_5), (sliceL 80 2816 256 sp_B_2_Bp_5, sliceL 80 2816 256 sp_B_2_Bm_5), (sliceL 80 2816 256 sp_B_3_Bp_5, sliceL 80 2816 256 sp_B_3_Bm_5), (sliceL 80 2816 256 sp_B_4_Bp_5, sliceL 80 2816 256 sp_B_4_Bm_5), (sliceL 80 2816 256 sp_B_5_Bp_5, sliceL 80 2816 256 sp_B_5_Bm_5), (sliceL 80 2816 256 sp_B_6_Bp_5, sliceL 80 2816 256 sp_B_6_Bm_5), (sliceL 80 2816 256 sp_B_7_Bp_5, sliceL 80 2816 256 sp_B_7_Bm_5)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 5 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 5 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 5 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 5 (0, 0)).1 (zone_B_11_bs.getD 5 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_1_Bp_5, sliceL 80 2816 256 sp_B_1_Bm_5), (sliceL 80 2816 256 sp_B_2_Bp_5, sliceL 80 2816 256 sp_B_2_Bm_5), (sliceL 80 2816 256 sp_B_3_Bp_5, sliceL 80 2816 256 sp_B_3_Bm_5), (sliceL 80 2816 256 sp_B_4_Bp_5, sliceL 80 2816 256 sp_B_4_Bm_5), (sliceL 80 2816 256 sp_B_5_Bp_5, sliceL 80 2816 256 sp_B_5_Bm_5), (sliceL 80 2816 256 sp_B_6_Bp_5, sliceL 80 2816 256 sp_B_6_Bm_5), (sliceL 80 2816 256 sp_B_7_Bp_5, sliceL 80 2816 256 sp_B_7_Bm_5)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_5 z_B_11_bm_5 t : ℝ) = _; rw [z_B_11_bp_5_eq, z_B_11_bm_5_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 6 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_1_Bp_6, sliceL 80 2816 256 sp_B_1_Bm_6), (sliceL 80 2816 256 sp_B_2_Bp_6, sliceL 80 2816 256 sp_B_2_Bm_6), (sliceL 80 2816 256 sp_B_3_Bp_6, sliceL 80 2816 256 sp_B_3_Bm_6), (sliceL 80 2816 256 sp_B_4_Bp_6, sliceL 80 2816 256 sp_B_4_Bm_6), (sliceL 80 2816 256 sp_B_5_Bp_6, sliceL 80 2816 256 sp_B_5_Bm_6), (sliceL 80 2816 256 sp_B_6_Bp_6, sliceL 80 2816 256 sp_B_6_Bm_6), (sliceL 80 2816 256 sp_B_7_Bp_6, sliceL 80 2816 256 sp_B_7_Bm_6)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 6 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 6 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 6 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 6 (0, 0)).1 (zone_B_11_bs.getD 6 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_1_Bp_6, sliceL 80 2816 256 sp_B_1_Bm_6), (sliceL 80 2816 256 sp_B_2_Bp_6, sliceL 80 2816 256 sp_B_2_Bm_6), (sliceL 80 2816 256 sp_B_3_Bp_6, sliceL 80 2816 256 sp_B_3_Bm_6), (sliceL 80 2816 256 sp_B_4_Bp_6, sliceL 80 2816 256 sp_B_4_Bm_6), (sliceL 80 2816 256 sp_B_5_Bp_6, sliceL 80 2816 256 sp_B_5_Bm_6), (sliceL 80 2816 256 sp_B_6_Bp_6, sliceL 80 2816 256 sp_B_6_Bm_6), (sliceL 80 2816 256 sp_B_7_Bp_6, sliceL 80 2816 256 sp_B_7_Bm_6)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_6 z_B_11_bm_6 t : ℝ) = _; rw [z_B_11_bp_6_eq, z_B_11_bm_6_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 7 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_1_Bp_7, sliceL 80 2816 256 sp_B_1_Bm_7), (sliceL 80 2816 256 sp_B_2_Bp_7, sliceL 80 2816 256 sp_B_2_Bm_7), (sliceL 80 2816 256 sp_B_3_Bp_7, sliceL 80 2816 256 sp_B_3_Bm_7), (sliceL 80 2816 256 sp_B_4_Bp_7, sliceL 80 2816 256 sp_B_4_Bm_7), (sliceL 80 2816 256 sp_B_5_Bp_7, sliceL 80 2816 256 sp_B_5_Bm_7), (sliceL 80 2816 256 sp_B_6_Bp_7, sliceL 80 2816 256 sp_B_6_Bm_7), (sliceL 80 2816 256 sp_B_7_Bp_7, sliceL 80 2816 256 sp_B_7_Bm_7)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_1_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 7 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 7 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 7 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 7 (0, 0)).1 (zone_B_11_bs.getD 7 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_1_Bp_7, sliceL 80 2816 256 sp_B_1_Bm_7), (sliceL 80 2816 256 sp_B_2_Bp_7, sliceL 80 2816 256 sp_B_2_Bm_7), (sliceL 80 2816 256 sp_B_3_Bp_7, sliceL 80 2816 256 sp_B_3_Bm_7), (sliceL 80 2816 256 sp_B_4_Bp_7, sliceL 80 2816 256 sp_B_4_Bm_7), (sliceL 80 2816 256 sp_B_5_Bp_7, sliceL 80 2816 256 sp_B_5_Bm_7), (sliceL 80 2816 256 sp_B_6_Bp_7, sliceL 80 2816 256 sp_B_6_Bm_7), (sliceL 80 2816 256 sp_B_7_Bp_7, sliceL 80 2816 256 sp_B_7_Bm_7)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_7 z_B_11_bm_7 t : ℝ) = _; rw [z_B_11_bp_7_eq, z_B_11_bm_7_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_1_BpFn, sp_B_1_BmFn, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 8 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_2_Bp_8, sliceL 80 2816 256 sp_B_2_Bm_8), (sliceL 80 2816 256 sp_B_3_Bp_8, sliceL 80 2816 256 sp_B_3_Bm_8), (sliceL 80 2816 256 sp_B_4_Bp_8, sliceL 80 2816 256 sp_B_4_Bm_8), (sliceL 80 2816 256 sp_B_5_Bp_8, sliceL 80 2816 256 sp_B_5_Bm_8), (sliceL 80 2816 256 sp_B_6_Bp_8, sliceL 80 2816 256 sp_B_6_Bm_8), (sliceL 80 2816 256 sp_B_7_Bp_8, sliceL 80 2816 256 sp_B_7_Bm_8)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_2_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_3_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 8 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 8 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 8 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 8 (0, 0)).1 (zone_B_11_bs.getD 8 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_2_Bp_8, sliceL 80 2816 256 sp_B_2_Bm_8), (sliceL 80 2816 256 sp_B_3_Bp_8, sliceL 80 2816 256 sp_B_3_Bm_8), (sliceL 80 2816 256 sp_B_4_Bp_8, sliceL 80 2816 256 sp_B_4_Bm_8), (sliceL 80 2816 256 sp_B_5_Bp_8, sliceL 80 2816 256 sp_B_5_Bm_8), (sliceL 80 2816 256 sp_B_6_Bp_8, sliceL 80 2816 256 sp_B_6_Bm_8), (sliceL 80 2816 256 sp_B_7_Bp_8, sliceL 80 2816 256 sp_B_7_Bm_8)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_8 z_B_11_bm_8 t : ℝ) = _; rw [z_B_11_bp_8_eq, z_B_11_bm_8_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_2_BpFn, sp_B_2_BmFn, sp_B_3_BpFn, sp_B_3_BmFn, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 9 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_4_Bp_9, sliceL 80 2816 256 sp_B_4_Bm_9), (sliceL 80 2816 256 sp_B_5_Bp_9, sliceL 80 2816 256 sp_B_5_Bm_9), (sliceL 80 2816 256 sp_B_6_Bp_9, sliceL 80 2816 256 sp_B_6_Bm_9), (sliceL 80 2816 256 sp_B_7_Bp_9, sliceL 80 2816 256 sp_B_7_Bm_9)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_4_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 9 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 9 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 9 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 9 (0, 0)).1 (zone_B_11_bs.getD 9 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_4_Bp_9, sliceL 80 2816 256 sp_B_4_Bm_9), (sliceL 80 2816 256 sp_B_5_Bp_9, sliceL 80 2816 256 sp_B_5_Bm_9), (sliceL 80 2816 256 sp_B_6_Bp_9, sliceL 80 2816 256 sp_B_6_Bm_9), (sliceL 80 2816 256 sp_B_7_Bp_9, sliceL 80 2816 256 sp_B_7_Bm_9)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_9 z_B_11_bm_9 t : ℝ) = _; rw [z_B_11_bp_9_eq, z_B_11_bm_9_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_4_BpFn, sp_B_4_BmFn, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 10 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_5_Bp_10, sliceL 80 2816 256 sp_B_5_Bm_10), (sliceL 80 2816 256 sp_B_6_Bp_10, sliceL 80 2816 256 sp_B_6_Bm_10), (sliceL 80 2816 256 sp_B_7_Bp_10, sliceL 80 2816 256 sp_B_7_Bm_10)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 10 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 10 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 10 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 10 (0, 0)).1 (zone_B_11_bs.getD 10 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_5_Bp_10, sliceL 80 2816 256 sp_B_5_Bm_10), (sliceL 80 2816 256 sp_B_6_Bp_10, sliceL 80 2816 256 sp_B_6_Bm_10), (sliceL 80 2816 256 sp_B_7_Bp_10, sliceL 80 2816 256 sp_B_7_Bm_10)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_10 z_B_11_bm_10 t : ℝ) = _; rw [z_B_11_bp_10_eq, z_B_11_bm_10_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 11 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_5_Bp_11, sliceL 80 2816 256 sp_B_5_Bm_11), (sliceL 80 2816 256 sp_B_6_Bp_11, sliceL 80 2816 256 sp_B_6_Bm_11), (sliceL 80 2816 256 sp_B_7_Bp_11, sliceL 80 2816 256 sp_B_7_Bm_11)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_5_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 11 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 11 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 11 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 11 (0, 0)).1 (zone_B_11_bs.getD 11 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_5_Bp_11, sliceL 80 2816 256 sp_B_5_Bm_11), (sliceL 80 2816 256 sp_B_6_Bp_11, sliceL 80 2816 256 sp_B_6_Bm_11), (sliceL 80 2816 256 sp_B_7_Bp_11, sliceL 80 2816 256 sp_B_7_Bm_11)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_11 z_B_11_bm_11 t : ℝ) = _; rw [z_B_11_bp_11_eq, z_B_11_bm_11_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_5_BpFn, sp_B_5_BmFn, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num; ring
  | 12 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_6_Bp_12, sliceL 80 2816 256 sp_B_6_Bm_12), (sliceL 80 2816 256 sp_B_7_Bp_12, sliceL 80 2816 256 sp_B_7_Bm_12)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_6_B_bd 12 _).2) m⟩
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 12 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 12 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 12 (0, 0)).1 (zone_B_11_bs.getD 12 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_6_Bp_12, sliceL 80 2816 256 sp_B_6_Bm_12), (sliceL 80 2816 256 sp_B_7_Bp_12, sliceL 80 2816 256 sp_B_7_Bm_12)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_12 z_B_11_bm_12 t : ℝ) = _; rw [z_B_11_bp_12_eq, z_B_11_bm_12_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_6_BpFn, sp_B_6_BmFn, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num
  | 13 =>
    have hsl := sum_list_laneInt (W := 80) (B := 74) (by omega) [(sliceL 80 2816 256 sp_B_7_Bp_13, sliceL 80 2816 256 sp_B_7_Bm_13)] (by norm_num) (fun pm hpm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl
      · exact fun m => ⟨lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 13 _).1) m, lane_sliceL_lt (fun k _ => (sp_B_7_B_bd 13 _).2) m⟩) t
    have heq : (laneInt 80 (zone_B_11_bs.getD 13 (0, 0)).1 (zone_B_11_bs.getD 13 (0, 0)).2 t : ℝ) = (([(sliceL 80 2816 256 sp_B_7_Bp_13, sliceL 80 2816 256 sp_B_7_Bm_13)].map fun pm => laneInt 80 pm.1 pm.2 t).sum : ℝ) := by change (laneInt 80 z_B_11_bp_13 z_B_11_bm_13 t : ℝ) = _; rw [z_B_11_bp_13_eq, z_B_11_bm_13_eq]; exact_mod_cast hsl
    rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, laneInt_sliceL 80 2816 256 _ _ t _ht, show 2816 + t = j - 1024 by omega, sp_B_7_BpFn, sp_B_7_BmFn]; norm_num
  | 14 => simp [zone_B_11_bs, laneInt, lane_zero]
  | _ + 15 => omega

lemma shard_B_11 : ∀ y : ℝ, (2 * (3840 : ℝ) - 1) / (2 * 64) ≤ y → y ≤ (2 * (4096 : ℝ) - 1) / (2 * 64) → 0 < gsum allTriples y := by
  refine grid_cover_pos (Q := 64) (j0 := 3840) (j1 := 4096) (by omega) (by omega) fun j hj1 hj2 u hu => ?_
  set t := j - 3840 with ht_def
  have ht : t < 256 := by omega
  push_cast
  set y := (j : ℝ) / 64 + u / (2 * 64) with hy_def
  have hy_ge : (2 * (3840 : ℝ) - 1) / (2 * 64) ≤ y := by (have hjR : (3840 : ℝ) ≤ j := by exact_mod_cast hj1); rw [abs_le] at hu; dsimp [y]; linarith only [hjR, hu.1]
  have hck := checkZoneShard_sound 80 2871232650956720826666361255909 8 256 zone_B_11_bs _ zone_B_11_fs zone_B_11_ok t ht hu
  have hsum_sp := shard_B_11_sp hj1 ht ht_def
  have hlen_bs : zone_B_11_bs.length = 14 + 1 := rfl
  push_cast at hck
  simp only [hlen_bs, List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_zero, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num] at hck
  rw [zone_poly_split 14 (fun i => (laneInt 80 (zone_B_11_bs.getD i (0, 0)).1 (zone_B_11_bs.getD i (0, 0)).2 t : ℝ)) _ zone_B_11_fs t u] at hck
  have hsp_rew : ∑ i ∈ range (14 + 1), (laneInt 80 (zone_B_11_bs.getD i (0, 0)).1 (zone_B_11_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (∑ p ∈ range (7 + 1), (laneInt 80 (sp_B_1_BpFn p) (sp_B_1_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (8 + 1), (laneInt 80 (sp_B_2_BpFn p) (sp_B_2_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (8 + 1), (laneInt 80 (sp_B_3_BpFn p) (sp_B_3_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (9 + 1), (laneInt 80 (sp_B_4_BpFn p) (sp_B_4_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (11 + 1), (laneInt 80 (sp_B_5_BpFn p) (sp_B_5_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (12 + 1), (laneInt 80 (sp_B_6_BpFn p) (sp_B_6_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) + (∑ p ∈ range (13 + 1), (laneInt 80 (sp_B_7_BpFn p) (sp_B_7_BmFn p) (j - 1024) : ℝ) / 2 ^ 64 * u ^ p) := by
    have h1 : ∀ i ∈ range (14 + 1), (laneInt 80 (zone_B_11_bs.getD i (0, 0)).1 (zone_B_11_bs.getD i (0, 0)).2 t : ℝ) / 2 ^ 64 * u ^ i = (if i < 8 then (laneInt 80 (sp_B_1_BpFn i) (sp_B_1_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 9 then (laneInt 80 (sp_B_2_BpFn i) (sp_B_2_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 9 then (laneInt 80 (sp_B_3_BpFn i) (sp_B_3_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 10 then (laneInt 80 (sp_B_4_BpFn i) (sp_B_4_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 12 then (laneInt 80 (sp_B_5_BpFn i) (sp_B_5_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 13 then (laneInt 80 (sp_B_6_BpFn i) (sp_B_6_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) + (if i < 14 then (laneInt 80 (sp_B_7_BpFn i) (sp_B_7_BmFn i) (j - 1024) : ℝ) / 2 ^ 64 * u ^ i else 0) := fun i hi => by rw [hsum_sp i (Finset.mem_range.mp hi)]; simp only [add_div, add_mul, ite_div, zero_div, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]; simp only [Finset.sum_add_distrib]
    rw [sum_range_ite_lt_B (14 + 1) (7 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (8 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (9 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (11 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (12 + 1) _ (by omega), sum_range_ite_lt_B (14 + 1) (13 + 1) _ (by omega)]
  have hg_eq := allTriples_eq_B y
  have hcTf := cT_ft_abs_le (y := y) (by linarith only [hy_ge])
  have htf_l : (0 : ℝ) ≤ ((1082747501 : ℝ) / 140737488355328) * gb (1 / 1024) 220 y := mul_nonneg (by norm_num) (by unfold gb; positivity)
  have hsp0 := sp_post_B_0 (y := y) (by linarith only [hy_ge])
  have hft0 := ft_om_B_0 (y := y) (by linarith only [hy_ge])
  have hsp1 := sp_B_1_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp1
  have hft1 := ft_om_B_1 (y := y) (by linarith only [hy_ge])
  have hsp2 := sp_B_2_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp2
  have hft2 := ft_om_B_2 (y := y) (by linarith only [hy_ge])
  have hsp3 := sp_B_3_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp3
  have hft3 := ft_om_B_3 (y := y) (by linarith only [hy_ge])
  have hsp4 := sp_B_4_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp4
  have hft4 := ft_om_B_4 (y := y) (by linarith only [hy_ge])
  have hsp5 := sp_B_5_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp5
  have hft5 := ft_om_B_5 (y := y) (by linarith only [hy_ge])
  have hsp6 := sp_B_6_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp6
  have hft6 := ft_om_B_6 (y := y) (by linarith only [hy_ge])
  have hsp7 := sp_B_7_sound (j := j) (by omega) (by omega) hu; rw [← hy_def] at hsp7
  have hft7 := ft_om_B_7 (y := y) (by linarith only [hy_ge])
  have hsp8 := sp_post_B_8 (y := y) (by linarith only [hy_ge])
  have hft8 := ft_post_B_8 (y := y) (by linarith only [hy_ge])
  have hsp9 := sp_om_B_9 (y := y) (by linarith only [hy_ge])
  have hft9 := ft_post_B_9 (y := y) (by linarith only [hy_ge])
  have hsp10 := sp_om_B_10 (y := y) (by linarith only [hy_ge])
  have hft10 := ft_post_B_10 (y := y) (by linarith only [hy_ge])
  have hsp11 := sp_om_B_11 (y := y) (by linarith only [hy_ge])
  have hft11 := ft_post_B_11 (y := y) (by linarith only [hy_ge])
  simp only [zone_B_11_fs, List.map_nil, List.sum_nil, add_zero] at hck
  rw [hsp_rew] at hck
  simp only [lane_zero, Nat.cast_zero, zero_div, add_zero] at hck
  linarith only [hck, hg_eq, htf_l, (abs_le.mp hcTf).1, (abs_le.mp hsp0).1, (abs_le.mp hft0).1, (abs_le.mp hsp1).1, (abs_le.mp hft1).1, (abs_le.mp hsp2).1, (abs_le.mp hft2).1, (abs_le.mp hsp3).1, (abs_le.mp hft3).1, (abs_le.mp hsp4).1, (abs_le.mp hft4).1, (abs_le.mp hsp5).1, (abs_le.mp hft5).1, (abs_le.mp hsp6).1, (abs_le.mp hft6).1, (abs_le.mp hsp7).1, (abs_le.mp hft7).1, (abs_le.mp hsp8).1, (abs_le.mp hft8).1, (abs_le.mp hsp9).1, (abs_le.mp hft9).1, (abs_le.mp hsp10).1, (abs_le.mp hft10).1, (abs_le.mp hsp11).1, (abs_le.mp hft11).1]

end SignUnc.Swar
