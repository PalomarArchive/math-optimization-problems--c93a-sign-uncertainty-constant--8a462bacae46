module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_3_d
import SUCert.SwarZone_A_13_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_3_q0 :
    checkZoneShard 80 (laneMask 80) 247226649108165670767090191452361 8 64 (shiftBs (0 * 80) zone_A_3_bs) (0 >>> (0 * 80)) (shiftFs (0 * 80) zone_A_3_fs) = true := by decide +kernel

end SignUnc.Swar
