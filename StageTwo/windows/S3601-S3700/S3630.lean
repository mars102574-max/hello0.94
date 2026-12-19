import Joins.G37
import Direct300.Search

namespace Direct300.S3630
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12982976267 12986387485 42253925200 42265570210

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3630
