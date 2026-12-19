import Direct300.Schedule

namespace Direct300.S0929

def slice : Slice := ⟨3544742906, 3548369748, 10804210282, 10815842252, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226678 := by decide +kernel

def plan : Schedule 3544742906 3548369748 10804210282 10815842252 :=
  .leaf slice bounds.1

end Direct300.S0929
