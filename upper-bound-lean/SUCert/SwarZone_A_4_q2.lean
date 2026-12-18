module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_4_d
import SUCert.SwarZone_A_0_q3

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_4_q2 :
    checkZoneShard 80 (laneMask 80) 245489497076828948250287297803445 8 64 (shiftBs (128 * 80) zone_A_4_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_4_fs) = true := by decide +kernel

end SignUnc.Swar
