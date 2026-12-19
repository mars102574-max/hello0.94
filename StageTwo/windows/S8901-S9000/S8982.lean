import Direct300.Schedule

namespace Direct300.S8982

def slice : Slice := ⟨30827558126, 30830836856, 104573127895, 104584771845, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204921 := by decide +kernel

def plan : Schedule 30827558126 30830836856 104573127895 104584771845 :=
  .leaf slice bounds.1

end Direct300.S8982
