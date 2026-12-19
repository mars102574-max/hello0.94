import Direct300.Schedule

namespace Direct300.S1323

def slice : Slice := ⟨4961793189, 4965364522, 15388888449, 15400533457, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223209 := by decide +kernel

def plan : Schedule 4961793189 4965364522 15388888449 15400533457 :=
  .leaf slice bounds.1

end Direct300.S1323
