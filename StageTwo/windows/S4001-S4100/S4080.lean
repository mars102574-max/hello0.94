import Direct300.Schedule

namespace Direct300.S4080

def slice : Slice := ⟨14513981335, 14517374918, 47494179442, 47505824451, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212099 := by decide +kernel

def plan : Schedule 14513981335 14517374918 47494179442 47505824451 :=
  .leaf slice bounds.1

end Direct300.S4080
