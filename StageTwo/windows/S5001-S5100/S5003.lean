import Direct300.Schedule

namespace Direct300.S5003

def slice : Slice := ⟨17631556841, 17634919769, 58241853211, 58253497159, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210183 := by decide +kernel

def plan : Schedule 17631556841 17634919769 58241853211 58253497159 :=
  .leaf slice bounds.1

end Direct300.S5003
