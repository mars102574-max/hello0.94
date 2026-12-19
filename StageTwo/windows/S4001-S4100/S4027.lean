import Direct300.Schedule

namespace Direct300.S4027

def slice : Slice := ⟨14334068515, 14337464062, 46876993945, 46888638953, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212222 := by decide +kernel

def plan : Schedule 14334068515 14337464062 46876993945 46888638953 :=
  .leaf slice bounds.1

end Direct300.S4027
