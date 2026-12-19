import Direct300.Schedule

namespace Direct300.S1491

def slice : Slice := ⟨5560093835, 5563645440, 17345250031, 17356895042, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221976 := by decide +kernel

def plan : Schedule 5560093835 5563645440 17345250031 17356895042 :=
  .leaf slice bounds.1

end Direct300.S1491
