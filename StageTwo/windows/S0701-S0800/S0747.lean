import Direct300.Schedule

namespace Direct300.S0747

def slice : Slice := ⟨2881347826, 2885012326, 8687191813, 8698823783, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229032 := by decide +kernel

def plan : Schedule 2881347826 2885012326 8687191813 8698823783 :=
  .leaf slice bounds.1

end Direct300.S0747
