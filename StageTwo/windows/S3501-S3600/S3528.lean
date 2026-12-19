import Direct300.Schedule

namespace Direct300.S3528

def slice : Slice := ⟨12634810303, 12638225849, 41066134238, 41077779249, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213472 := by decide +kernel

def plan : Schedule 12634810303 12638225849 41066134238 41077779249 :=
  .leaf slice bounds.1

end Direct300.S3528
