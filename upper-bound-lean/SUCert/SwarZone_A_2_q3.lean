module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_2_d
import SUCert.SwarZone_A_4_q3

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_2_q3 :
    checkZoneShard 80 (laneMask 80) 247382569794691827681559358461074 8 64 (shiftBs (192 * 80) zone_A_2_bs) (0 >>> (192 * 80)) (shiftFs (192 * 80) zone_A_2_fs) = true := by decide +kernel

end SignUnc.Swar
