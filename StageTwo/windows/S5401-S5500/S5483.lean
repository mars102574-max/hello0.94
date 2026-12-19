import Joins.G55
import Direct300.Search

namespace Direct300.S5483
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19242485302 19245834771 63830948925 63842592876

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5483
