import Direct300.Schedule

namespace Direct300.S4881

def slice : Slice := ⟨17221056407, 17224422981, 56821291383, 56832935334, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210411 := by decide +kernel

def plan : Schedule 17221056407 17224422981 56821291383 56832935334 :=
  .leaf slice bounds.1

end Direct300.S4881
