import Direct300.Schedule

namespace Direct300.S2979

def slice : Slice := ⟨10752768957, 10756210410, 34673024063, 34684669071, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215091 := by decide +kernel

def plan : Schedule 10752768957 10756210410 34673024063 34684669071 :=
  .leaf slice bounds.1

end Direct300.S2979
