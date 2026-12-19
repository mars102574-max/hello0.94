import Direct300.Schedule

namespace Direct300.S2978

def slice : Slice := ⟨10749327451, 10752768957, 34661379051, 34673024063, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215095 := by decide +kernel

def plan : Schedule 10749327451 10752768957 34661379051 34673024063 :=
  .leaf slice bounds.1

end Direct300.S2978
