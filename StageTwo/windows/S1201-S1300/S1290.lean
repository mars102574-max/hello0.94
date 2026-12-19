import Direct300.Schedule

namespace Direct300.S1290

def slice : Slice := ⟨4843868163, 4847443693, 15004603137, 15016248148, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223471 := by decide +kernel

def plan : Schedule 4843868163 4847443693 15004603137 15016248148 :=
  .leaf slice bounds.1

end Direct300.S1290
