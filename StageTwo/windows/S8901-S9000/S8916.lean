import Direct300.Schedule

namespace Direct300.S8916

def slice : Slice := ⟨30611127305, 30614407070, 103804627237, 103816271184, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204986 := by decide +kernel

def plan : Schedule 30611127305 30614407070 103804627237 103816271184 :=
  .leaf slice bounds.1

end Direct300.S8916
