module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_3_d
import SUCert.SwarZone_A_0_q2

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_3_q1 :
    checkZoneShard 80 (laneMask 80) 247226649108165670767090191452361 8 64 (shiftBs (64 * 80) zone_A_3_bs) (0 >>> (64 * 80)) (shiftFs (64 * 80) zone_A_3_fs) = true := by decide +kernel

end SignUnc.Swar
