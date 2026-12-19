import Direct300.Schedule

namespace Direct300.S8981

def slice : Slice := ⟨30824279381, 30827558126, 104561483948, 104573127895, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204922 := by decide +kernel

def plan : Schedule 30824279381 30827558126 104561483948 104573127895 :=
  .leaf slice bounds.1

end Direct300.S8981
