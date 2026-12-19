import Joins.G18
import Direct300.Search

namespace Direct300.S1732
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6413019188 6416546365 20151697306 20163342313

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1732
