import BSDRank2.KuriharaCoreCAP
import BSDRank2.ManinPart3CAP

namespace BSDRank2
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section
theorem kur_709a1_p7_nu1a : kuriharaNu1Zero 709 p1At_709a1 invAt_709a1 7 43 3 = true := rfl
theorem kur_709a1_p7_s1 :
    kurSumRows 709 p1At_709a1 invAt_709a1 7 43 3 757 2 28767 3785 0 5 0 0 = (2256179123, 22562532) := rfl
end
end BSDRank2
