import Direct300.Schedule

namespace Direct300.S0750

def slice : Slice := ⟨2892340626, 2896004427, 8722087723, 8733719693, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228988 := by decide +kernel

def plan : Schedule 2892340626 2896004427 8722087723 8733719693 :=
  .leaf slice bounds.1

end Direct300.S0750
