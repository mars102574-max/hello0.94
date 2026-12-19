import Direct300.Schedule

namespace Direct300.S0561

def slice : Slice := ⟨2195263088, 2198978208, 6523645463, 6535277434, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 232195 := by decide +kernel

def plan : Schedule 2195263088 2198978208 6523645463 6535277434 :=
  .leaf slice bounds.1

end Direct300.S0561
