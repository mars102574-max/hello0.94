import Joins.G29
import Direct300.Search

namespace Direct300.S2854
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10322172984 10325621065 33217397883 33229042894

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2854
