import Direct300.Schedule

namespace Direct300.S3671

def slice : Slice := ⟨13122802072, 13126211587, 42731370588, 42743015597, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213095 := by decide +kernel

def plan : Schedule 13122802072 13126211587 42731370588 42743015597 :=
  .leaf slice bounds.1

end Direct300.S3671
