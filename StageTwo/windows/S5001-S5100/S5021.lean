import Direct300.Schedule

namespace Direct300.S5021

def slice : Slice := ⟨17692085046, 17695447444, 58451444301, 58463088248, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210150 := by decide +kernel

def plan : Schedule 17692085046 17695447444 58451444301 58463088248 :=
  .leaf slice bounds.1

end Direct300.S5021
