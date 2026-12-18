module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_5_d
import SUCert.SwarZone_A_7_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_5_q2 :
    checkZoneShard 80 (laneMask 80) 188861751081687196908039840980445 8 64 (shiftBs (128 * 80) zone_A_5_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_5_fs) = true := by decide +kernel

end SignUnc.Swar
