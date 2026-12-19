import Direct300.Schedule

namespace Direct300.S4749

def slice : Slice := ⟨16776400255, 16779770885, 55284290063, 55295934011, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210665 := by decide +kernel

def plan : Schedule 16776400255 16779770885 55284290063 55295934011 :=
  .leaf slice bounds.1

end Direct300.S4749
