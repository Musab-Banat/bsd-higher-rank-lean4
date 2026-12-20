import BSDRank2.KuriharaCoreCAP
import BSDRank2.ManinPart3CAP

namespace BSDRank2
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section
theorem kur_709a1_p7_nu1b : kuriharaNu1Zero 709 p1At_709a1 invAt_709a1 7 757 2 = true := rfl
theorem kur_709a1_p7_s9 :
    kurSumRows 709 p1At_709a1 invAt_709a1 7 43 3 757 2 28767 3785 38 4 0 0 = (35694269389, 356950820) := rfl
end
end BSDRank2
