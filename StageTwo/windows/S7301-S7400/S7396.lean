import Joins.G74
import Direct300.Search

namespace Direct300.S7396
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25606441236 25609747460 86105824138 86117468090

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7396
