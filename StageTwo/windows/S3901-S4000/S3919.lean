import Joins.G40
import Direct300.Search

namespace Direct300.S3919
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13967127532 13970527170 45619332926 45630977934

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3919
