import Direct300.Schedule

namespace Direct300.S1096

def slice : Slice := ⟨4148026633, 4151625421, 12746749209, 12758381179, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224925 := by decide +kernel

def plan : Schedule 4148026633 4151625421 12746749209 12758381179 :=
  .leaf slice bounds.1

end Direct300.S1096
