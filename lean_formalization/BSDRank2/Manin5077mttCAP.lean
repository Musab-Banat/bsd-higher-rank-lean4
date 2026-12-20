import BSDRank2.Manin5077BaseCAP

namespace BSDRank2

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section

theorem mtt3_derived_5077a1_from_p1 :
    checkMTT3DerivedBST 5077 p1At_5077a1 invAt_5077a1 (-1) certMTT3_5077a1 = true := by decide

end
end BSDRank2
