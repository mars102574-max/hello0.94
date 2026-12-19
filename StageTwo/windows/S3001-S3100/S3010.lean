import Joins.G31
import Direct300.Search

namespace Direct300.S3010
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10859430018 10862869875 35034019354 35045664364

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3010
