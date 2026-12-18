module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_0_b
public import SUCert.SwarZone_A_0_f0
public import SUCert.SwarZone_A_0_f1
public import SUCert.SwarZone_A_0_f2
public import SUCert.SwarZone_A_0_f3

@[expose] public section

noncomputable section

namespace SignUnc.Swar

def zone_A_0_fs : List (List (Nat × Nat) × List (Nat × Nat)) := [
  ([(z_A_0_e0_p_0, z_A_0_e0_m_0), (z_A_0_e0_p_1, z_A_0_e0_m_1), (z_A_0_e0_p_2, z_A_0_e0_m_2), (z_A_0_e0_p_3, z_A_0_e0_m_3), (z_A_0_e0_p_4, z_A_0_e0_m_4), (z_A_0_e0_p_5, z_A_0_e0_m_5)], [(z_A_0_t0_p_0, z_A_0_t0_m_0), (z_A_0_t0_p_1, z_A_0_t0_m_1), (z_A_0_t0_p_2, z_A_0_t0_m_2), (z_A_0_t0_p_3, z_A_0_t0_m_3), (z_A_0_t0_p_4, z_A_0_t0_m_4), (z_A_0_t0_p_5, z_A_0_t0_m_5), (z_A_0_t0_p_6, z_A_0_t0_m_6), (z_A_0_t0_p_7, z_A_0_t0_m_7)]),
  ([(z_A_0_e1_p_0, z_A_0_e1_m_0), (z_A_0_e1_p_1, z_A_0_e1_m_1), (z_A_0_e1_p_2, z_A_0_e1_m_2), (z_A_0_e1_p_3, z_A_0_e1_m_3), (z_A_0_e1_p_4, z_A_0_e1_m_4), (z_A_0_e1_p_5, z_A_0_e1_m_5)], [(z_A_0_t1_p_0, z_A_0_t1_m_0), (z_A_0_t1_p_1, z_A_0_t1_m_1), (z_A_0_t1_p_2, z_A_0_t1_m_2), (z_A_0_t1_p_3, z_A_0_t1_m_3), (z_A_0_t1_p_4, z_A_0_t1_m_4), (z_A_0_t1_p_5, z_A_0_t1_m_5), (z_A_0_t1_p_6, z_A_0_t1_m_6), (z_A_0_t1_p_7, z_A_0_t1_m_7), (z_A_0_t1_p_8, z_A_0_t1_m_8), (z_A_0_t1_p_9, z_A_0_t1_m_9)]),
  ([(z_A_0_e2_p_0, z_A_0_e2_m_0), (z_A_0_e2_p_1, z_A_0_e2_m_1), (z_A_0_e2_p_2, z_A_0_e2_m_2), (z_A_0_e2_p_3, z_A_0_e2_m_3), (z_A_0_e2_p_4, z_A_0_e2_m_4), (z_A_0_e2_p_5, z_A_0_e2_m_5)], [(z_A_0_t2_p_0, z_A_0_t2_m_0), (z_A_0_t2_p_1, z_A_0_t2_m_1), (z_A_0_t2_p_2, z_A_0_t2_m_2), (z_A_0_t2_p_3, z_A_0_t2_m_3), (z_A_0_t2_p_4, z_A_0_t2_m_4), (z_A_0_t2_p_5, z_A_0_t2_m_5), (z_A_0_t2_p_6, z_A_0_t2_m_6), (z_A_0_t2_p_7, z_A_0_t2_m_7), (z_A_0_t2_p_8, z_A_0_t2_m_8), (z_A_0_t2_p_9, z_A_0_t2_m_9), (z_A_0_t2_p_10, z_A_0_t2_m_10), (z_A_0_t2_p_11, z_A_0_t2_m_11), (z_A_0_t2_p_12, z_A_0_t2_m_12), (z_A_0_t2_p_13, z_A_0_t2_m_13), (z_A_0_t2_p_14, z_A_0_t2_m_14)]),
  ([(z_A_0_e3_p_0, z_A_0_e3_m_0), (z_A_0_e3_p_1, z_A_0_e3_m_1), (z_A_0_e3_p_2, z_A_0_e3_m_2), (z_A_0_e3_p_3, z_A_0_e3_m_3), (z_A_0_e3_p_4, z_A_0_e3_m_4)], [(z_A_0_t3_p_0, z_A_0_t3_m_0), (z_A_0_t3_p_1, z_A_0_t3_m_1), (z_A_0_t3_p_2, z_A_0_t3_m_2), (z_A_0_t3_p_3, z_A_0_t3_m_3), (z_A_0_t3_p_4, z_A_0_t3_m_4), (z_A_0_t3_p_5, z_A_0_t3_m_5), (z_A_0_t3_p_6, z_A_0_t3_m_6), (z_A_0_t3_p_7, z_A_0_t3_m_7), (z_A_0_t3_p_8, z_A_0_t3_m_8), (z_A_0_t3_p_9, z_A_0_t3_m_9), (z_A_0_t3_p_10, z_A_0_t3_m_10), (z_A_0_t3_p_11, z_A_0_t3_m_11), (z_A_0_t3_p_12, z_A_0_t3_m_12), (z_A_0_t3_p_13, z_A_0_t3_m_13), (z_A_0_t3_p_14, z_A_0_t3_m_14)]),
  ([(z_A_0_e4_p_0, z_A_0_e4_m_0), (z_A_0_e4_p_1, z_A_0_e4_m_1), (z_A_0_e4_p_2, z_A_0_e4_m_2), (z_A_0_e4_p_3, z_A_0_e4_m_3), (z_A_0_e4_p_4, z_A_0_e4_m_4)], [(z_A_0_t4_p_0, z_A_0_t4_m_0), (z_A_0_t4_p_1, z_A_0_t4_m_1), (z_A_0_t4_p_2, z_A_0_t4_m_2), (z_A_0_t4_p_3, z_A_0_t4_m_3), (z_A_0_t4_p_4, z_A_0_t4_m_4), (z_A_0_t4_p_5, z_A_0_t4_m_5), (z_A_0_t4_p_6, z_A_0_t4_m_6), (z_A_0_t4_p_7, z_A_0_t4_m_7), (z_A_0_t4_p_8, z_A_0_t4_m_8), (z_A_0_t4_p_9, z_A_0_t4_m_9), (z_A_0_t4_p_10, z_A_0_t4_m_10), (z_A_0_t4_p_11, z_A_0_t4_m_11), (z_A_0_t4_p_12, z_A_0_t4_m_12), (z_A_0_t4_p_13, z_A_0_t4_m_13), (z_A_0_t4_p_14, z_A_0_t4_m_14)]),
  ([(z_A_0_e5_p_0, z_A_0_e5_m_0), (z_A_0_e5_p_1, z_A_0_e5_m_1), (z_A_0_e5_p_2, z_A_0_e5_m_2), (z_A_0_e5_p_3, z_A_0_e5_m_3), (z_A_0_e5_p_4, z_A_0_e5_m_4)], [(z_A_0_t5_p_0, z_A_0_t5_m_0), (z_A_0_t5_p_1, z_A_0_t5_m_1), (z_A_0_t5_p_2, z_A_0_t5_m_2), (z_A_0_t5_p_3, z_A_0_t5_m_3), (z_A_0_t5_p_4, z_A_0_t5_m_4), (z_A_0_t5_p_5, z_A_0_t5_m_5), (z_A_0_t5_p_6, z_A_0_t5_m_6), (z_A_0_t5_p_7, z_A_0_t5_m_7), (z_A_0_t5_p_8, z_A_0_t5_m_8), (z_A_0_t5_p_9, z_A_0_t5_m_9), (z_A_0_t5_p_10, z_A_0_t5_m_10), (z_A_0_t5_p_11, z_A_0_t5_m_11), (z_A_0_t5_p_12, z_A_0_t5_m_12), (z_A_0_t5_p_13, z_A_0_t5_m_13), (z_A_0_t5_p_14, z_A_0_t5_m_14)]),
  ([(z_A_0_e6_p_0, z_A_0_e6_m_0), (z_A_0_e6_p_1, z_A_0_e6_m_1), (z_A_0_e6_p_2, z_A_0_e6_m_2), (z_A_0_e6_p_3, z_A_0_e6_m_3)], [(z_A_0_t6_p_0, z_A_0_t6_m_0), (z_A_0_t6_p_1, z_A_0_t6_m_1), (z_A_0_t6_p_2, z_A_0_t6_m_2), (z_A_0_t6_p_3, z_A_0_t6_m_3), (z_A_0_t6_p_4, z_A_0_t6_m_4), (z_A_0_t6_p_5, z_A_0_t6_m_5), (z_A_0_t6_p_6, z_A_0_t6_m_6), (z_A_0_t6_p_7, z_A_0_t6_m_7), (z_A_0_t6_p_8, z_A_0_t6_m_8), (z_A_0_t6_p_9, z_A_0_t6_m_9), (z_A_0_t6_p_10, z_A_0_t6_m_10), (z_A_0_t6_p_11, z_A_0_t6_m_11), (z_A_0_t6_p_12, z_A_0_t6_m_12), (z_A_0_t6_p_13, z_A_0_t6_m_13), (z_A_0_t6_p_14, z_A_0_t6_m_14)]),
  ([(z_A_0_e7_p_0, z_A_0_e7_m_0), (z_A_0_e7_p_1, z_A_0_e7_m_1), (z_A_0_e7_p_2, z_A_0_e7_m_2), (z_A_0_e7_p_3, z_A_0_e7_m_3)], [(z_A_0_t7_p_0, z_A_0_t7_m_0), (z_A_0_t7_p_1, z_A_0_t7_m_1), (z_A_0_t7_p_2, z_A_0_t7_m_2), (z_A_0_t7_p_3, z_A_0_t7_m_3), (z_A_0_t7_p_4, z_A_0_t7_m_4), (z_A_0_t7_p_5, z_A_0_t7_m_5), (z_A_0_t7_p_6, z_A_0_t7_m_6), (z_A_0_t7_p_7, z_A_0_t7_m_7), (z_A_0_t7_p_8, z_A_0_t7_m_8)]),
  ([(z_A_0_e8_p_0, z_A_0_e8_m_0), (z_A_0_e8_p_1, z_A_0_e8_m_1), (z_A_0_e8_p_2, z_A_0_e8_m_2), (z_A_0_e8_p_3, z_A_0_e8_m_3)], [(z_A_0_t8_p_0, z_A_0_t8_m_0), (z_A_0_t8_p_1, z_A_0_t8_m_1), (z_A_0_t8_p_2, z_A_0_t8_m_2), (z_A_0_t8_p_3, z_A_0_t8_m_3), (z_A_0_t8_p_4, z_A_0_t8_m_4), (z_A_0_t8_p_5, z_A_0_t8_m_5), (z_A_0_t8_p_6, z_A_0_t8_m_6)]),
  ([(z_A_0_e9_p_0, z_A_0_e9_m_0), (z_A_0_e9_p_1, z_A_0_e9_m_1), (z_A_0_e9_p_2, z_A_0_e9_m_2), (z_A_0_e9_p_3, z_A_0_e9_m_3)], [(z_A_0_t9_p_0, z_A_0_t9_m_0), (z_A_0_t9_p_1, z_A_0_t9_m_1), (z_A_0_t9_p_2, z_A_0_t9_m_2), (z_A_0_t9_p_3, z_A_0_t9_m_3), (z_A_0_t9_p_4, z_A_0_t9_m_4), (z_A_0_t9_p_5, z_A_0_t9_m_5)]),
  ([(z_A_0_e10_p_0, z_A_0_e10_m_0), (z_A_0_e10_p_1, z_A_0_e10_m_1), (z_A_0_e10_p_2, z_A_0_e10_m_2)], [(z_A_0_t10_p_0, z_A_0_t10_m_0), (z_A_0_t10_p_1, z_A_0_t10_m_1), (z_A_0_t10_p_2, z_A_0_t10_m_2), (z_A_0_t10_p_3, z_A_0_t10_m_3), (z_A_0_t10_p_4, z_A_0_t10_m_4)]),
  ([(z_A_0_e11_p_0, z_A_0_e11_m_0), (z_A_0_e11_p_1, z_A_0_e11_m_1), (z_A_0_e11_p_2, z_A_0_e11_m_2)], [(z_A_0_t11_p_0, z_A_0_t11_m_0), (z_A_0_t11_p_1, z_A_0_t11_m_1), (z_A_0_t11_p_2, z_A_0_t11_m_2), (z_A_0_t11_p_3, z_A_0_t11_m_3)])
]
end SignUnc.Swar
