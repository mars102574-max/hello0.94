import Joins.G90
import Direct300.Search

namespace Direct300.S8911
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30594728241 30598008085 103746407489 103758051438

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8911
