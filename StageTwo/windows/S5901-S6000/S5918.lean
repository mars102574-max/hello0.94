import Direct300.Schedule

namespace Direct300.S5918

def slice : Slice := ⟨20697054144, 20700392476, 68896066918, 68907710867, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208646 := by decide +kernel

def plan : Schedule 20697054144 20700392476 68896066918 68907710867 :=
  .leaf slice bounds.1

end Direct300.S5918
