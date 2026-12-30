

This is my first literate haskell file


> twice x = x + 2

we are going to replace x with 5 and we expect =>

```
twice (5 :: Integer) => {{twice (5 :: Integer)}}
```


```
{{:set -XTypeApplications}}

:type fmap @Maybe
{{:type fmap @Maybe}}

:type fmap @Either
{{:type fmap @Either}}
```


