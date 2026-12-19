import Direct300.Schedule

namespace Direct300.S5819

def slice : Slice := ⟨20366436884, 20369777671, 67743315926, 67754959876, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208800 := by decide +kernel

def plan : Schedule 20366436884 20369777671 67743315926 67754959876 :=
  .leaf slice bounds.1

end Direct300.S5819
