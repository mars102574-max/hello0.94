import Direct300.Schedule

namespace Direct300.S8698

def slice : Slice := ⟨29895759036, 29899042281, 101266246267, 101277890214, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205203 := by decide +kernel

def plan : Schedule 29895759036 29899042281 101266246267 101277890214 :=
  .leaf slice bounds.1

end Direct300.S8698
