import Direct300.Schedule

namespace Direct300.S7831

def slice : Slice := ⟨27042864982, 27046163071, 91170942131, 91182586079, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206131 := by decide +kernel

def plan : Schedule 27042864982 27046163071 91170942131 91182586079 :=
  .leaf slice bounds.1

end Direct300.S7831
