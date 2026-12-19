import Direct300.Schedule

namespace Direct300.S2989

def slice : Slice := ⟨10787181164, 10790622100, 34789474158, 34801119166, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215059 := by decide +kernel

def plan : Schedule 10787181164 10790622100 34789474158 34801119166 :=
  .leaf slice bounds.1

end Direct300.S2989
