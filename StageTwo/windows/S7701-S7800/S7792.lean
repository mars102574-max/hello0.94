import Direct300.Schedule

namespace Direct300.S7792

def slice : Slice := ⟨26914225338, 26917524136, 90716828103, 90728472052, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206175 := by decide +kernel

def plan : Schedule 26914225338 26917524136 90716828103 90728472052 :=
  .leaf slice bounds.1

end Direct300.S7792
