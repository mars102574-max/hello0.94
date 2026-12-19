import Direct300.Schedule

namespace Direct300.S2767

def slice : Slice := ⟨10021979879, 10025432762, 32204282062, 32215927074, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215806 := by decide +kernel

def plan : Schedule 10021979879 10025432762 32204282062 32215927074 :=
  .leaf slice bounds.1

end Direct300.S2767
