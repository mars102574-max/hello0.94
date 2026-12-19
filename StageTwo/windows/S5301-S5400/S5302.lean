import Joins.G54
import Direct300.Search

namespace Direct300.S5302
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18635786508 18639140897 61723394082 61735038035

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5302
