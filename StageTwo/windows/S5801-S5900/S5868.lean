import Joins.G59
import Direct300.Search

namespace Direct300.S5868
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20530106105 20533445671 68313869448 68325513396

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5868
