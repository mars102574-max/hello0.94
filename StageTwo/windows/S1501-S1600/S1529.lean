import Direct300.Schedule

namespace Direct300.S1529

def slice : Slice := ⟨5694978115, 5698525593, 17787760391, 17799405399, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221718 := by decide +kernel

def plan : Schedule 5694978115 5698525593 17787760391 17799405399 :=
  .leaf slice bounds.1

end Direct300.S1529
