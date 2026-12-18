module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_8_d
import SUCert.SwarZone_A_19

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_8_q1 :
    checkZoneShard 80 (laneMask 80) 143544636713673299137669101779668 8 128 (shiftBs (128 * 80) zone_A_8_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_8_fs) = true := by decide +kernel

end SignUnc.Swar
