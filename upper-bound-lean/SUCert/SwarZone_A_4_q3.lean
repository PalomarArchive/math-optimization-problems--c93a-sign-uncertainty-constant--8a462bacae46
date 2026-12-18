module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_4_d
import SUCert.SwarZone_A_15_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_4_q3 :
    checkZoneShard 80 (laneMask 80) 245489497076828948250287297803445 8 64 (shiftBs (192 * 80) zone_A_4_bs) (0 >>> (192 * 80)) (shiftFs (192 * 80) zone_A_4_fs) = true := by decide +kernel

end SignUnc.Swar
