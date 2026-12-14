import BSD2.CertsBase

namespace BSD2Certs

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

noncomputable section

theorem k7_c08 : sumKurihara7DC 12 19017 2377 = 0 := by decide
theorem k7_c09 : sumKurihara7DC 12 21394 2377 = 1 := by decide
theorem k7_c10 : sumKurihara7DC 12 23771 2377 = 0 := by decide
theorem k7_c11 : sumKurihara7DC 12 26148 2377 = 6 := by decide

end

end BSD2Certs
