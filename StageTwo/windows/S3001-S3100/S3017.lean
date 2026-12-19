import Direct300.Schedule

namespace Direct300.S3017

def slice : Slice := ⟨10883507941, 10886947440, 35115534420, 35127179432, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214969 := by decide +kernel

def plan : Schedule 10883507941 10886947440 35115534420 35127179432 :=
  .leaf slice bounds.1

end Direct300.S3017
